import CubicalSignatureNativePrefixDirectedPullbacks
import CubicalSignatureNativePrefixCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice.Attachment

open PrincipalMatching (DirectedStages)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend)

universe u

variable {stages : DirectedStages.{u}} {K D S : Chain.{u,u+1} stages}
variable (guard : ChainMap K D) (boundary : ChainMap K S)

abbrev atStage (a : stages.Stage) : Context.{u} := pushout (guard.atStage a) (boundary.atStage a)
abbrev seedAt (a : stages.Stage) := seed (guard.atStage a) (boundary.atStage a)
abbrev cellAt (a : stages.Stage) := cell (guard.atStage a) (boundary.atStage a)

private theorem advance_glue {a b : stages.Stage} (step : stages.reaches a b) :
    (boundary.atStage a).thenMap ((S.advance step).thenMap (seedAt guard boundary b)) =
      (guard.atStage a).thenMap ((D.advance step).thenMap (cellAt guard boundary b)) :=
  (congrArg (fun map => map.thenMap (seedAt guard boundary b)) (boundary.natural step).symm).trans
    ((congrArg (K.advance step).thenMap (glue (guard.atStage b) (boundary.atStage b))).trans
      (congrArg (fun map => map.thenMap (cellAt guard boundary b)) (guard.natural step)))

def advance {a b : stages.Stage} (step : stages.reaches a b) : Map (atStage guard boundary a) (atStage guard boundary b) :=
  descend (guard.atStage a) (boundary.atStage a)
    ((S.advance step).thenMap (seedAt guard boundary b)) ((D.advance step).thenMap (cellAt guard boundary b))
    (advance_glue guard boundary step)

private theorem advance_identity (a : stages.Stage) :
    advance guard boundary (stages.refl a) = Map.identityMap (atStage guard boundary a) :=
  SignatureNativePrefixCellAttachment.ext (guard.atStage a) (boundary.atStage a)
    (congrArg (fun map => map.thenMap (seedAt guard boundary a)) (S.advance_identity a))
    (congrArg (fun map => map.thenMap (cellAt guard boundary a)) (D.advance_identity a))

private theorem advance_compose {a b c : stages.Stage} (first : stages.reaches a b) (next : stages.reaches b c) :
    (advance guard boundary first).thenMap (advance guard boundary next) =
      advance guard boundary (stages.trans first next) :=
  SignatureNativePrefixCellAttachment.ext (guard.atStage a) (boundary.atStage a)
    (congrArg (fun map => map.thenMap (seedAt guard boundary c)) (S.advance_compose first next))
    (congrArg (fun map => map.thenMap (cellAt guard boundary c)) (D.advance_compose first next))

/-- The actual attachment at every stage, with both original maps retained. -/
def diagram : Chain.{u,u+1} stages where
  stage := atStage guard boundary
  advance := advance guard boundary
  identity {a _} point := congrArg (fun map => map.apply point) (advance_identity guard boundary a)
  compose first next point := congrArg (fun map => map.apply point) (advance_compose guard boundary first next)

def seedTransformation : ChainMap S (diagram guard boundary) :=
  ⟨seedAt guard boundary, fun _ => rfl⟩

def cellTransformation : ChainMap D (diagram guard boundary) :=
  ⟨cellAt guard boundary, fun _ => rfl⟩

abbrev ofColimits : Context.{u} := pushout guard.colimit boundary.colimit
abbrev finalSeed := seed guard.colimit boundary.colimit
abbrev finalCell := cell guard.colimit boundary.colimit

private theorem stage_glue (a : stages.Stage) :
    (boundary.atStage a).thenMap ((S.inclusion a).thenMap (finalSeed guard boundary)) =
      (guard.atStage a).thenMap ((D.inclusion a).thenMap (finalCell guard boundary)) :=
  congrArg (K.inclusion a).thenMap (glue guard.colimit boundary.colimit)

/-- Send an original attached stage to the attachment of original colimits. -/
def stageComparison (a : stages.Stage) : Map (atStage guard boundary a) (ofColimits guard boundary) :=
  descend (guard.atStage a) (boundary.atStage a) ((S.inclusion a).thenMap (finalSeed guard boundary))
    ((D.inclusion a).thenMap (finalCell guard boundary)) (stage_glue guard boundary a)

def cone : Cocone (diagram guard boundary) (ofColimits guard boundary) where
  maps := stageComparison guard boundary
  compatible {_ _} step :=
    SignatureNativePrefixCellAttachment.ext (guard.atStage _) (boundary.atStage _)
      (congrArg (fun map => map.thenMap (finalSeed guard boundary)) (S.inclusion_advance step))
      (congrArg (fun map => map.thenMap (finalCell guard boundary)) (D.inclusion_advance step))

abbrev compare : Map (diagram guard boundary).colimit (ofColimits guard boundary) :=
  (cone guard boundary).factor

private theorem inverse_glue :
    boundary.colimit.thenMap (seedTransformation guard boundary).colimit =
      guard.colimit.thenMap (cellTransformation guard boundary).colimit :=
  K.ext fun a => congrArg (fun map => map.thenMap ((diagram guard boundary).inclusion a))
    (glue (guard.atStage a) (boundary.atStage a))

def inverse : Map (ofColimits guard boundary) (diagram guard boundary).colimit :=
  descend guard.colimit boundary.colimit (seedTransformation guard boundary).colimit
    (cellTransformation guard boundary).colimit (inverse_glue guard boundary)

theorem compare_inverse :
    (compare guard boundary).thenMap (inverse guard boundary) =
      Map.identityMap (diagram guard boundary).colimit :=
  (diagram guard boundary).ext fun a =>
    SignatureNativePrefixCellAttachment.ext (guard.atStage a) (boundary.atStage a) rfl rfl

theorem inverse_compare :
    (inverse guard boundary).thenMap (compare guard boundary) = Map.identityMap (ofColimits guard boundary) :=
  SignatureNativePrefixCellAttachment.ext guard.colimit boundary.colimit
    (S.ext fun _ => rfl) (D.ext fun _ => rfl)

/-- Colimit formation preserves the whole guarded attachment. The
    comparison respects the original seed and cell on both sides. -/
def iso : Iso (diagram guard boundary).colimit (ofColimits guard boundary) where
  forward := compare guard boundary
  backward := inverse guard boundary
  backward_forward point := congrArg (fun map => map.apply point) (compare_inverse guard boundary)
  forward_backward point := congrArg (fun map => map.apply point) (inverse_compare guard boundary)

theorem iso_forward_stage (a : stages.Stage) :
    ((diagram guard boundary).inclusion a).thenMap (iso guard boundary).forward = stageComparison guard boundary a := rfl

theorem iso_backward_stage (a : stages.Stage) :
    (stageComparison guard boundary a).thenMap (iso guard boundary).backward = (diagram guard boundary).inclusion a :=
  SignatureNativePrefixCellAttachment.ext (guard.atStage a) (boundary.atStage a) rfl rfl

theorem iso_forward_seed :
    (seedTransformation guard boundary).colimit.thenMap (iso guard boundary).forward = finalSeed guard boundary :=
  S.ext fun _ => rfl

theorem iso_forward_cell :
    (cellTransformation guard boundary).colimit.thenMap (iso guard boundary).forward = finalCell guard boundary :=
  D.ext fun _ => rfl

section Slice

variable {A : Context.{u}} (overSeed : Over S A) (overCell : Over D A)
variable (fits : ∀ a, (boundary.atStage a).thenMap (overSeed.project a) =
  (guard.atStage a).thenMap (overCell.project a))

def over : Over (diagram guard boundary) A where
  project a := descend (guard.atStage a) (boundary.atStage a) (overSeed.project a) (overCell.project a) (fits a)
  compatible {_ _} step :=
    SignatureNativePrefixCellAttachment.ext (guard.atStage _) (boundary.atStage _)
      (overSeed.compatible step) (overCell.compatible step)

include fits in
private theorem final_glue :
    boundary.colimit.thenMap overSeed.projection = guard.colimit.thenMap overCell.projection :=
  K.ext fun a => fits a

abbrev finalProjection : Map (ofColimits guard boundary) A :=
  descend guard.colimit boundary.colimit overSeed.projection overCell.projection
    (final_glue guard boundary overSeed overCell fits)

theorem compare_over : (iso guard boundary).forward.thenMap (finalProjection guard boundary overSeed overCell fits) =
    (over guard boundary overSeed overCell fits).projection :=
  (diagram guard boundary).ext fun a =>
    SignatureNativePrefixCellAttachment.ext (guard.atStage a) (boundary.atStage a) rfl rfl

def compareOver : FamilyMap (over guard boundary overSeed overCell fits).projection
    (finalProjection guard boundary overSeed overCell fits) (Map.identityMap A) :=
  ⟨(iso guard boundary).forward, fun point =>
    congrArg (fun map => map.apply point) (compare_over guard boundary overSeed overCell fits)⟩

def inverseOver : FamilyMap (finalProjection guard boundary overSeed overCell fits)
    (over guard boundary overSeed overCell fits).projection (Map.identityMap A) where
  value := (iso guard boundary).backward
  over point := (congrArg (fun map => map.apply ((iso guard boundary).backward.apply point))
    (compare_over guard boundary overSeed overCell fits)).symm.trans
      (congrArg (finalProjection guard boundary overSeed overCell fits).apply
        ((iso guard boundary).forward_backward point))

end Slice

end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice.Attachment
