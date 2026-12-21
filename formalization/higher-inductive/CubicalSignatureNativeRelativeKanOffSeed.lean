import CubicalSignatureNativeRelativeKanBoxSmallness
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanOffSeed

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Stage StageMap StageArrow Algebra)
open SignatureNativePrefixRecursiveCellTower.Ordinal (retagMap unit seedAt)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap baseMap_monic)
open SignatureNativeRelativeKanBoxSignature (signature firstStage BoxCylinder originalFace)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanBoxContinuity (BoxSupport history)
open SignatureNativeRelativeKanCompletion (completed free chosen chosenKan seedUnit)
open SignatureNativeRelativeKanBoxAlgebras (readChoices algebra_read)
open SignatureNativeRelativeKanBoxSmallness (newCell newCell_operation)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativePathInputRule (evaluateCube_endpoint)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching

universe u

noncomputable section

variable {A : Context.{u}} (X : Object A)

private abbrev firstMap :=
  baseMap (SupportOrdinal.least (Support := BoxSupport.{u})) (completed X)

private theorem retag_before {before after : Stage (signature A)} {target : Algebra (signature A)}
    (same : before = after) (f : StageMap (signature A) before target) :
    (retagMap same f).before.val = (((congrArg Stage.before same).symm ▸ Move.id after.before :
      Move after.before before.before).val).thenMap f.before.val := by
  cases same
  rfl

private theorem firstMap_seed : (firstMap X).before.val = (seedUnit X).val := by
  let start := SupportOrdinal.start BoxSupport.{u}
  let ordinal := SupportOrdinal.shape BoxSupport.{u}
  have keeps :
      SignatureNativePrefixRecursiveCellTower.Ordinal.advance (signature A) ordinal X
        (a := start) (b := start) (SupportOrdinal.least (Support := BoxSupport.{u}) start) =
      StageArrow.id (SignatureNativePrefixRecursiveCellTower.Ordinal.stage (signature A) ordinal X start) :=
    (SignatureNativePrefixRecursiveCellTower.Ordinal.history (signature A) ordinal X start).advance_id start
  unfold firstMap baseMap seedUnit unit seedAt
  rw [retag_before, keeps]
  rfl

private def upperProbe {d : Nat} (box : (boxes X).At d) : (BoxCylinder X).At d :=
  (box, ⟨endPosition true⟩)

private theorem clock_ne {d : Nat} : (endPosition true : (representable 1).At d) ≠ endPosition false := by
  intro same
  open SignatureNativeClockEndpoints (readSign readSign_end) in
  exact Bool.noConfusion ((readSign_end (d := d) true).symm.trans ((congrArg readSign same).trans (readSign_end false)))

private theorem upperProbe_outside {d : Nat} (box : (boxes X).At d) (inactive : ¬ box.val.extent.holds CubeSub.identity) :
    ¬ (originalFace X).Holds (upperProbe X box) := by
  rintro (wall | cap)
  · exact inactive wall
  · exact clock_ne ((single_holds false (upperProbe X box).2).mp cap)

private theorem upperRead {d : Nat} (target : Algebra (signature A)) (box : (boxes target.carrier).At d) :
    (SignatureNativeRelativeKanBoxAlgebras.kan (readChoices target)).compose box.val box.property =
      target.operation.val.apply (upperProbe target.carrier box) :=
  (evaluateCube_endpoint target.carrier.total ((readChoices target).fill.apply box) true).symm.trans
    (congrArg (fun map => map.apply (upperProbe target.carrier box)) (algebra_read target))

private theorem reads_first {d : Nat} (box : (boxes X).At d) :
    (firstMap X).after.val.apply ((firstStage X).operation.val.apply (upperProbe X box)) =
      let lifted := (SignatureNativeRelativeKanBoxArity.map (seedUnit X)).apply box
      (chosenKan X).compose lifted.val lifted.property := by
  have same := congrArg (fun map => map.apply (upperProbe X box)) (firstMap X).onOperations
  let read := (firstMap X).before
  have beforeEq : read = seedUnit X := Subtype.ext (firstMap_seed X)
  have reads := same.trans (congrArg (fun into => (free X).operation.val.apply
    ((SignatureNativeRelativeKanBoxSignature.inputMap into).apply (upperProbe X box))) beforeEq)
  exact reads.trans (upperRead (free X) ((SignatureNativeRelativeKanBoxArity.map (seedUnit X)).apply box)).symm

/-- An original box whose wall does not cover the generic probe has a
    new chosen upper cell, distinct from every seed cube. -/
theorem chosen_compose_off_seed {d : Nat} (box : (boxes X).At d)
    (inactive : ¬ box.val.extent.holds CubeSub.identity) (old : X.total.At d) :
    let lifted := (SignatureNativeRelativeKanBoxArity.map (seedUnit X)).apply box
    (chosenKan X).compose lifted.val lifted.property ≠ (seedUnit X).val.apply old := by
  intro lifted same
  have onSeed : (firstMap X).after.val.apply ((firstStage X).inclusion.val.apply old) =
      (seedUnit X).val.apply old :=
    (congrArg (fun map => map.apply old) (firstMap X).onSeed).trans (congrArg (fun map => map.apply old) (firstMap_seed X))
  have mono := (baseMap_monic (SupportOrdinal.least (Support := BoxSupport.{u})) (completed X)).2
  have cells := mono d ((reads_first X box).trans (same.trans onSeed.symm))
  have visible := congrArg (newCell X) cells
  rw [newCell_operation X (upperProbe X box) (upperProbe_outside X box inactive)] at visible
  change some (upperProbe X box) = none at visible
  contradiction

section Composite

variable {Q : Context.{u}} (base : Map A Q) (baseKan : Kan Cofibrations.original base)

abbrev compositeOver := (free X).carrier.project.thenMap base

abbrev compositeKan := DependentSum.composedKan baseKan (chosenKan X)

def graphFamily : FamilyMap (X.project.thenMap base) (compositeOver X base) (Map.identityMap Q) :=
  ⟨(seedUnit X).val, fun point => congrArg (fun (map : Map X.total A) => base.apply (map.apply point)) (seedUnit X).property⟩

variable {d : Nat} (box : Box (compositeOver X base) d)
  (allowed : Cofibrations.original.allows box.extent) (cap : X.total.At d)
  (side : Wall X.total box.extent) (capRead : (seedUnit X).val.apply cap = box.cap)
  (sideRead : ∀ {e} (probe : CubeSub d e) (active : box.extent.holds probe),
    (seedUnit X).val.apply (side.value probe active) = box.side.value probe active)

private abbrev inner := DependentSum.secondBox baseKan box allowed

private def sourceBox : Box X.project d where
  parameter := (inner X base baseKan box allowed).parameter
  extent := box.extent
  cap := cap
  side := side
  capAt := (congrArg (fun map => map.apply cap) (seedUnit X).property).symm.trans
    ((congrArg (free X).carrier.project.apply capRead).trans (inner X base baseKan box allowed).capAt)
  sideAt probe active := (congrArg (fun map => map.apply (side.value probe active)) (seedUnit X).property).symm.trans
    ((congrArg (free X).carrier.project.apply (sideRead probe active)).trans
      ((inner X base baseKan box allowed).sideAt probe active))
  lower probe active := (SignatureNativeRelativeKanCompletion.seedUnit_mono X _)
    (((seedUnit X).val.natural (side.value probe active) (CubeSub.close false)).symm.trans
      ((congrArg (fun value => (free X).carrier.total.restrict value (CubeSub.close false)) (sideRead probe active)).trans
        ((box.lower probe active).trans
          ((congrArg (fun value => (free X).carrier.total.restrict value probe) capRead).symm.trans
            ((seedUnit X).val.natural cap probe)))))

include cap side capRead sideRead in
/-- The composite Kan also adds an off-seed cell when all cap and side
    values lie on the seed. The full parameter line of the inner call
    is arbitrary and is not required to come from a seed cube. -/
theorem copied_boundary_off_seed (inactive : ¬ box.extent.holds CubeSub.identity) (old : X.total.At d) :
    (compositeKan X base baseKan).compose box allowed ≠ (seedUnit X).val.apply old := by
  let prior : (boxes X).At d := ⟨sourceBox X base baseKan box allowed cap side capRead sideRead, allowed⟩
  let copied := (SignatureNativeRelativeKanBoxArity.map (seedUnit X)).apply prior
  have reads : copied.val = inner X base baseKan box allowed :=
    Box.ext_components rfl rfl capRead (fun probe oldActive _ => sideRead probe oldActive)
  intro same
  exact chosen_compose_off_seed X prior inactive old
    (((chosenKan X).compose_equal reads copied.property allowed).trans same)

theorem graph_box_off_seed (original : Box (X.project.thenMap base) d)
    (admitted : Cofibrations.original.allows original.extent)
    (inactive : ¬ original.extent.holds CubeSub.identity) (old : X.total.At d) :
    (compositeKan X base baseKan).compose ((graphFamily X base).mapBox original) admitted ≠
      (seedUnit X).val.apply old :=
  copied_boundary_off_seed X base baseKan ((graphFamily X base).mapBox original) admitted
    original.cap original.side rfl (fun _ _ => rfl) inactive old

end Composite
end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanOffSeed
