import CubicalSignatureNativePrefixDirectedPullbacks
import CubicalSignatureNativePrefixFiniteCellAttachments

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice.CellBlock

open PrincipalMatching (DirectedStages)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open SignatureNativePrefixFiniteCellAttachments (Cell Presentation simultaneous)

universe u

noncomputable section

variable {stages : DirectedStages.{u}} {S : Chain.{u,u+1} stages}
variable {n : Nat} {K D : Fin n → Chain.{u,u+1} stages}
variable (guard : ∀ i, ChainMap (K i) (D i)) (boundary : ∀ i, ChainMap (K i) S)

def cellsAt (a : stages.Stage) (i : Fin n) : Cell (S.stage a) :=
  ⟨(K i).stage a, (D i).stage a, (guard i).atStage a, (boundary i).atStage a⟩

def limitCells (i : Fin n) : Cell S.colimit :=
  ⟨(K i).colimit, (D i).colimit, (guard i).colimit, (boundary i).colimit⟩

abbrev atStage (a : stages.Stage) : Presentation (cellsAt guard boundary a) :=
  simultaneous (cellsAt guard boundary a)

abbrev atLimit : Presentation (limitCells guard boundary) := simultaneous (limitCells guard boundary)

def advance {a b : stages.Stage} (step : stages.reaches a b) : Map (atStage guard boundary a).total
    (atStage guard boundary b).total :=
  (atStage guard boundary a).name {
    onSeed := (S.advance step).thenMap (atStage guard boundary b).component.onSeed
    onCell i := ((D i).advance step).thenMap ((atStage guard boundary b).component.onCell i)
    agrees i :=
      (congrArg (fun map => map.thenMap (atStage guard boundary b).component.onSeed) ((boundary i).natural step).symm).trans
        ((congrArg ((K i).advance step).thenMap ((atStage guard boundary b).component.agrees i)).trans
          (congrArg (fun map => map.thenMap ((atStage guard boundary b).component.onCell i)) ((guard i).natural step))) }

/-- Simultaneous blocks with the same list of distinct cell slots at all
    stages, but with varying guards, seeds, and arities. -/
def diagram : Chain.{u,u+1} stages where
  stage a := (atStage guard boundary a).total
  advance step := advance guard boundary step
  identity {a _} point := by
    have reads : advance guard boundary (stages.refl a) = Map.identityMap (atStage guard boundary a).total :=
      (atStage guard boundary a).ext
        (congrArg (fun map => map.thenMap (atStage guard boundary a).component.onSeed) (S.advance_identity a))
        (fun i => congrArg (fun map => map.thenMap ((atStage guard boundary a).component.onCell i))
          ((D i).advance_identity a))
    exact congrArg (fun map => map.apply point) reads
  compose {_ _ c _} first next point := by
    have reads : (advance guard boundary first).thenMap (advance guard boundary next) =
        advance guard boundary (stages.trans first next) :=
      (atStage guard boundary _).ext
        (congrArg (fun map => map.thenMap (atStage guard boundary c).component.onSeed) (S.advance_compose first next))
        (fun i => congrArg (fun map => map.thenMap ((atStage guard boundary c).component.onCell i))
          ((D i).advance_compose first next))
    exact congrArg (fun map => map.apply point) reads

def seedTransformation : ChainMap S (diagram guard boundary) :=
  ⟨fun a => (atStage guard boundary a).component.onSeed, fun _ => rfl⟩

def cellTransformation (i : Fin n) : ChainMap (D i) (diagram guard boundary) :=
  ⟨fun a => (atStage guard boundary a).component.onCell i, fun _ => rfl⟩

def stageComparison (a : stages.Stage) : Map (atStage guard boundary a).total (atLimit guard boundary).total :=
  (atStage guard boundary a).name {
    onSeed := (S.inclusion a).thenMap (atLimit guard boundary).component.onSeed
    onCell i := ((D i).inclusion a).thenMap ((atLimit guard boundary).component.onCell i)
    agrees i := congrArg ((K i).inclusion a).thenMap ((atLimit guard boundary).component.agrees i) }

def cone : Cocone (diagram guard boundary) (atLimit guard boundary).total where
  maps := stageComparison guard boundary
  compatible {_ _} step :=
    (atStage guard boundary _).ext
      (congrArg (fun map => map.thenMap (atLimit guard boundary).component.onSeed) (S.inclusion_advance step))
      (fun i => congrArg (fun map => map.thenMap ((atLimit guard boundary).component.onCell i))
        ((D i).inclusion_advance step))

def inverse : Map (atLimit guard boundary).total (diagram guard boundary).colimit :=
  (atLimit guard boundary).name {
    onSeed := (seedTransformation guard boundary).colimit
    onCell i := (cellTransformation guard boundary i).colimit
    agrees i := (K i).ext fun a =>
      congrArg (fun map => map.thenMap ((diagram guard boundary).inclusion a))
        ((atStage guard boundary a).component.agrees i) }

/-- The canonical comparison keeps every individual cell slot as well
    as the shared seed. -/
def iso : Iso (diagram guard boundary).colimit (atLimit guard boundary).total where
  forward := (cone guard boundary).factor
  backward := inverse guard boundary
  backward_forward point := by
    have equal : (cone guard boundary).factor.thenMap (inverse guard boundary) =
        Map.identityMap (diagram guard boundary).colimit :=
      (diagram guard boundary).ext fun a => (atStage guard boundary a).ext rfl (fun _ => rfl)
    exact congrArg (fun map => map.apply point) equal
  forward_backward point := by
    have equal : (inverse guard boundary).thenMap (cone guard boundary).factor =
        Map.identityMap (atLimit guard boundary).total :=
      (atLimit guard boundary).ext (S.ext fun _ => rfl) (fun i => (D i).ext fun _ => rfl)
    exact congrArg (fun map => map.apply point) equal

theorem iso_stage (a : stages.Stage) :
    ((diagram guard boundary).inclusion a).thenMap (iso guard boundary).forward =
      stageComparison guard boundary a := rfl

theorem iso_seed :
    (seedTransformation guard boundary).colimit.thenMap (iso guard boundary).forward =
      (atLimit guard boundary).component.onSeed :=
  S.ext fun _ => rfl

theorem iso_cell (i : Fin n) :
    (cellTransformation guard boundary i).colimit.thenMap (iso guard boundary).forward =
      (atLimit guard boundary).component.onCell i :=
  (D i).ext fun _ => rfl

theorem iso_backward_seed :
    (atLimit guard boundary).component.onSeed.thenMap (iso guard boundary).backward =
      (seedTransformation guard boundary).colimit := rfl

theorem iso_backward_cell (i : Fin n) :
    ((atLimit guard boundary).component.onCell i).thenMap (iso guard boundary).backward =
      (cellTransformation guard boundary i).colimit := rfl

section Over

variable {A : Context.{u}} (overSeed : Over S A) (overCell : ∀ i, Over (D i) A)
variable (fits : ∀ a i, ((boundary i).atStage a).thenMap (overSeed.project a) =
  ((guard i).atStage a).thenMap ((overCell i).project a))

def over : Over (diagram guard boundary) A where
  project a := (atStage guard boundary a).name ⟨overSeed.project a, fun i => (overCell i).project a, fits a⟩
  compatible {_ _} step :=
    (atStage guard boundary _).ext (overSeed.compatible step) (fun i => (overCell i).compatible step)

def limitProjection : Map (atLimit guard boundary).total A :=
  (atLimit guard boundary).name ⟨overSeed.projection, fun i => (overCell i).projection,
    fun i => (K i).ext fun a => fits a i⟩

theorem iso_over :
    (iso guard boundary).forward.thenMap (limitProjection guard boundary overSeed overCell fits) =
      (over guard boundary overSeed overCell fits).projection :=
  (diagram guard boundary).ext fun a => (atStage guard boundary a).ext rfl (fun _ => rfl)

def compareOver : FamilyMap (over guard boundary overSeed overCell fits).projection
    (limitProjection guard boundary overSeed overCell fits) (Map.identityMap A) :=
  ⟨(iso guard boundary).forward, fun point =>
    congrArg (fun map => map.apply point) (iso_over guard boundary overSeed overCell fits)⟩

def inverseOver : FamilyMap (limitProjection guard boundary overSeed overCell fits)
    (over guard boundary overSeed overCell fits).projection (Map.identityMap A) where
  value := (iso guard boundary).backward
  over point := (congrArg (fun map => map.apply ((iso guard boundary).backward.apply point))
    (iso_over guard boundary overSeed overCell fits)).symm.trans
      (congrArg (limitProjection guard boundary overSeed overCell fits).apply ((iso guard boundary).forward_backward point))

end Over

end
end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice.CellBlock
