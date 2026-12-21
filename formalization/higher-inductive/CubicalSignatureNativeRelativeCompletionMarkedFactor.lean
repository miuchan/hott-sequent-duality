import CubicalSignatureNativeRelativeKanSeedContraction
import CubicalSignatureNativeRelativeKanCompletion

namespace NatCubical.Glue.Sections.SignatureNativeRelativeCompletionMarkedFactor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts completion)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (ContractedFibres UniformFillers)

universe u

noncomputable section

variable {S T U : Context.{u}} (name : Map S T) (insert : Map S U) (over : Map U T)
  (reads : insert.thenMap over = name) (lifting : Lifts name) (kan : Kan Cofibrations.original over)

include reads lifting kan in
private theorem sectionExists : ∃ sectionMap : Map T U, name.thenMap sectionMap = insert ∧ sectionMap.thenMap over = Map.identityMap T :=
  lifting over kan insert (Map.identityMap T) reads

private def centre : Map T U := Classical.choose (sectionExists name insert over reads lifting kan)

private theorem centre_seed : name.thenMap (centre name insert over reads lifting kan) = insert :=
  (Classical.choose_spec (sectionExists name insert over reads lifting kan)).1

private theorem centre_over : (centre name insert over reads lifting kan).thenMap over = Map.identityMap T :=
  (Classical.choose_spec (sectionExists name insert over reads lifting kan)).2

private def ends (side : Bool) : Map U U :=
  if side then Map.identityMap U else over.thenMap (centre name insert over reads lifting kan)

private theorem ends_over (side : Bool) : (ends name insert over reads lifting kan side).thenMap over = over := by
  cases side
  · exact congrArg over.thenMap (centre_over name insert over reads lifting kan)
  · rfl

private abbrev request := pathRequest over (constantLine over) (ends name insert over reads lifting kan)
  (ends_over name insert over reads lifting kan)

private theorem seedPath_reads : (insert.thenMap (constant U)).thenMap (relativeEndsMap over) =
    insert.thenMap (request name insert over reads lifting kan) := by
  apply Map.equal_of_apply_eq
  intro d point
  let named := insert.apply point
  apply RelativeEnds.ext over
  · exact (over.natural named CubeSub.weaken).symm
  · funext side
    have atFace := congrArg (fun map => map.apply named) (constant_endpoint U side)
    cases side
    · exact atFace.trans ((congrArg (centre name insert over reads lifting kan).apply
        (congrArg (fun map => map.apply point) reads)).trans
        (congrArg (fun map => map.apply point) (centre_seed name insert over reads lifting kan))).symm
    · exact atFace

include name reads lifting kan in
/-- A chosen Kan factor of a left-lifting name has uniformly
    contractible fibres if its own seed map has the same left lifting.
    The contraction uses the actual relative endpoint fibration and is
    forced to be constant on the original seed. -/
def contracted (insertLifts : Lifts insert) : ContractedFibres over := by
  let witnesses := insertLifts (relativeEndsMap over) (relativeEndsKan over kan)
    (insert.thenMap (constant U)) (request name insert over reads lifting kan) (seedPath_reads name insert over reads lifting kan)
  let line := Classical.choose witnesses
  have atEnds := (Classical.choose_spec witnesses).2
  exact {
    centre := centre name insert over reads lifting kan
    sectionAt := fun point => congrArg (fun map => map.apply point) (centre_over name insert over reads lifting kan)
    line := line.apply
    overLine := fun point => congrArg (fun map => (map.apply point).named) atEnds
    lower := fun point => congrArg (fun map => (map.apply point).point false) atEnds
    upper := fun point => congrArg (fun map => (map.apply point).point true) atEnds
    natural := line.natural }

def completedUniform (seed : Object T) (anodyne : Lifts seed.project) :
    UniformFillers (over := (free seed).carrier.project) Cofibrations.original :=
  (contracted seed.project (seedUnit seed).val (free seed).carrier.project (seedUnit seed).property
    anodyne (chosenKan seed) (completion seed)).toUniformFillers (chosenKan seed)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeCompletionMarkedFactor
