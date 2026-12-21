import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeGuardedCellCornerKan
import CubicalSignatureNativeVariableBaseAttachmentLifting
import CubicalSignatureNativeUniformFaceLifting

namespace NatCubical.Glue.Sections.SignatureNativeLeftMapFaces

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst Space restrict curry uncurry curry_uncurry uncurry_curry)
open SignatureNativeGuardedCellCorners (Goal corner)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeVariableBaseAttachmentLifting (transpose evaluate)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

private def flip (X Y : Context.{u}) : Map (Product X Y) (Product Y X) :=
  ⟨Prod.swap, fun _ _ => rfl⟩

private abbrev nameSecond {X Y Z : Context.{u}} (m : Map (Product X Y) Z) :=
  transpose ((flip Y X).thenMap m)

section Product

variable {X Y : Context.{u}} (i : Map X Y) (left : Lifts i)
variable {K E B : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  (p : Map E B) (fibrant : Kan Cofibrations.original p)
  (side : Map (Product Y (faceContext face)) E) (goal : Map (Product Y K) B)
  (start : Map (Product X K) E)
  (sideOver : side.thenMap p = (tensor (Map.identityMap Y) (inclusion face)).thenMap goal)
  (startOver : start.thenMap p = (tensor i (Map.identityMap K)).thenMap goal)
  (overlap : (tensor i (Map.identityMap (faceContext face))).thenMap side =
    (tensor (Map.identityMap X) (inclusion face)).thenMap start)

include sideOver in
private def request : Map Y (Goal face p) where
  apply y := ⟨((nameSecond goal).apply y, (nameSecond side).apply y), Map.equal_of_apply_eq fun probe =>
    congrArg (fun m => m.apply ((nameMap y).apply probe.2, probe.1)) sideOver⟩
  natural y sub := Subtype.ext (Prod.ext ((nameSecond goal).natural y sub) ((nameSecond side).natural y sub))

include startOver overlap in
private theorem request_reads : (nameSecond start).thenMap (corner face p) =
    i.thenMap (request face p side goal sideOver) := by
  apply Map.equal_of_apply_eq
  intro d x
  apply Subtype.ext
  apply Prod.ext
  · apply Map.equal_of_apply_eq
    intro e probe
    let before := (nameMap x).apply probe.2
    have moved := congrArg (fun m => m.apply probe.2) (nameMap_natural i x)
    exact (congrArg (fun m => m.apply (before, probe.1)) startOver).trans
      (congrArg (fun after => goal.apply (after, probe.1)) moved)
  · apply Map.equal_of_apply_eq
    intro e probe
    let before := (nameMap x).apply probe.2
    have moved := congrArg (fun m => m.apply probe.2) (nameMap_natural i x)
    exact (congrArg (fun m => m.apply (before, probe.1)) overlap).symm.trans
      (congrArg (fun after => side.apply (after, probe.1)) moved)

include left fibrant sideOver startOver overlap in
/-- An original left map lifts after tensoring with an arbitrary
    parameter, relative to the entire originally prescribed face.
    The test map may be any chosen relative Kan projection. -/
theorem liftProduct :
    ∃ found : Map (Product Y K) E, found.thenMap p = goal ∧
      (tensor (Map.identityMap Y) (inclusion face)).thenMap found = side ∧
      (tensor i (Map.identityMap K)).thenMap found = start := by
  obtain ⟨filled, before, after⟩ := left (corner face p)
    (SignatureNativeGuardedCellCornerKan.kan face p fibrant) (nameSecond start)
    (request face p side goal sideOver) (request_reads i face p side goal start sideOver startOver overlap)
  refine ⟨(flip Y K).thenMap (evaluate filled), ?_, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    rintro d ⟨y, slot⟩
    have reads := congrArg (fun m => (m.apply y).val.1.apply (slot, genericCube d)) after
    exact reads.trans (congrArg (fun x => goal.apply (x, slot)) (nameMap_generic y))
  · apply Map.equal_of_apply_eq
    rintro d ⟨y, slot⟩
    have reads := congrArg (fun m => (m.apply y).val.2.apply (slot, genericCube d)) after
    exact reads.trans (congrArg (fun x => side.apply (x, slot)) (nameMap_generic y))
  · apply Map.equal_of_apply_eq
    rintro d ⟨x, slot⟩
    have reads := congrArg (fun m => (m.apply x).apply (slot, genericCube d)) before
    exact reads.trans (congrArg (fun y => start.apply (y, slot)) (nameMap_generic x))

end Product

section Maps

variable {A : Context.{u}} {S T : Object A} (i : Move S T) (left : Lifts i.val) (target : Object A)

private abbrev observe {K D E : Context.{u}} {overD : Map D A} {overE : Map E A} (name : Map K (Space overD overE)) :=
  (uncurry overD overE name).val

private theorem observe_injective {K D E : Context.{u}} {overD : Map D A} {overE : Map E A}
    {f g : Map K (Space overD overE)} (agrees : observe f = observe g) : f = g :=
  (curry_uncurry overD overE f).symm.trans
    ((congrArg (curry overD overE) (Subtype.ext agrees)).trans (curry_uncurry overD overE g))

abbrev restriction : Map (Space T.project target.project) (Space S.project target.project) :=
  restrict S.project target.project T.project i.val i.property

include left in
/-- Restriction along any original left map lifts every original
    parametric face in the actual untruncated relative mapping spaces. -/
theorem faceLifts (kan : Kan Cofibrations.original target.project) : FaceLifts (restriction i target) := by
  intro K face side goal same
  let requested := (fst T.total K).thenMap T.project
  have together : (tensor i.val (Map.identityMap (faceContext face))).thenMap (observe side) =
      (tensor (Map.identityMap S.total) (inclusion face)).thenMap (observe goal) := by
    apply Map.equal_of_apply_eq
    rintro d ⟨point, slot⟩
    exact congrArg (fun m => (m.apply slot).val.apply (point, genericCube d)) same
  have overStart : (observe goal).thenMap target.project = (tensor i.val (Map.identityMap K)).thenMap requested :=
    (uncurry _ _ goal).property.trans (Map.equal_of_apply_eq fun point =>
      (congrArg (fun m => m.apply point.1) i.property).symm)
  obtain ⟨filled, over, atSide, atSeed⟩ :=
    liftProduct i.val left face target.project kan (observe side) requested (observe goal) (uncurry _ _ side).property overStart together
  let named := (⟨filled, over⟩ : SignatureNativePrefixRelativeMapSpaces.ParameterMap T.project target.project)
  let found := curry T.project target.project named
  have read : observe found = filled := congrArg Subtype.val (uncurry_curry T.project target.project named)
  refine ⟨found, ?_, ?_⟩
  · apply observe_injective
    apply Map.equal_of_apply_eq
    rintro d ⟨point, slot⟩
    exact (congrArg (fun m => m.apply (point, (inclusion face).apply slot)) read).trans
      (congrArg (fun m => m.apply (point, slot)) atSide)
  · apply observe_injective
    apply Map.equal_of_apply_eq
    rintro d ⟨point, slot⟩
    exact (congrArg (fun m => m.apply (i.val.apply point, slot)) read).trans
      (congrArg (fun m => m.apply (point, slot)) atSeed)

def uniform (kan : Kan Cofibrations.original target.project) :
    UniformFillers (over := restriction i target) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform (restriction i target) (faceLifts i left target kan)

end Maps
end
end NatCubical.Glue.Sections.SignatureNativeLeftMapFaces
