import CubicalSignatureNativeSmallAttachmentCotensorKan
import CubicalSignatureNativeCheckedLoopHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensorOnePaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseCotensors
open SignatureNativeSmallAttachmentCotensor (evaluateFamily vertexBlock)
open SignatureNativeLinePathSpans (displayed trajectory name trajectory_name)
open SignatureNativeCheckedLoopHomotopy (stationary evaluationUniform evaluateFamily_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

private def newest (d : Nat) : CubeSub 1 (d+1) := fun _ => .literal 0 true

/-- Put the single parameter of the cotensor first in the whole line. -/
def toLine (d : Nat) : CubeSub (1+d) (d+1) := join CubeSub.weaken (newest d)

def toBlock (d : Nat) : CubeSub (d+1) (1+d) := Fin.cases (clocks 1 d 0) (exterior 1 d)

private theorem newest_block (d : Nat) : (newest d).thenDo (toBlock d) = clocks 1 d := by
  funext i
  exact Fin.cases rfl (fun impossible => impossible.elim0) i

private theorem weaken_block (d : Nat) : CubeSub.weaken.thenDo (toBlock d) = exterior 1 d :=
  rfl

theorem toLine_toBlock (d : Nat) : (toLine d).thenDo (toBlock d) = CubeSub.identity := by
  rw [toLine, join_after, newest_block, weaken_block]
  simpa only [cube_right_identity] using join_split (n := 1) (d := d) (CubeSub.identity : CubeSub (1+d) (1+d))

theorem toBlock_toLine (d : Nat) : (toBlock d).thenDo (toLine d) = CubeSub.identity := by
  funext i
  refine Fin.cases ?_ (fun old => ?_) i
  · exact congrFun (clocks_join (n := 1) (CubeSub.weaken : CubeSub d (d+1)) (newest d)) 0
  · exact congrFun (exterior_join (n := 1) (CubeSub.weaken : CubeSub d (d+1)) (newest d)) old

theorem toLine_natural {d e : Nat} (sub : CubeSub d e) :
    (toLine d).thenDo sub.lift = (extend 1 sub).thenDo (toLine e) := by
  rw [toLine, join_after, toLine, extend_join, weaken_lift]
  rfl

theorem toBlock_natural {d e : Nat} (sub : CubeSub d e) :
    sub.lift.thenDo (toBlock e) = (toBlock d).thenDo (extend 1 sub) := by
  calc
    _ = ((toBlock d).thenDo (toLine d)).thenDo (sub.lift.thenDo (toBlock e)) :=
      (congrArg (fun cube => cube.thenDo (sub.lift.thenDo (toBlock e))) (toBlock_toLine d)).symm.trans
        (cube_left_identity _)
    _ = (toBlock d).thenDo (((toLine d).thenDo sub.lift).thenDo (toBlock e)) := by
      rw [cube_compose, cube_compose (toLine d)]
    _ = _ := by rw [toLine_natural, cube_compose (extend 1 sub), toLine_toBlock, cube_right_identity]

private theorem signed (d : Nat) (side : Bool) :
    (toLine d).thenDo (CubeSub.close side) = vertexBlock (CubeSub.close side : CubeSub 1 0) d := by
  have same : (newest d).thenDo (CubeSub.close side) = (CubeSub.close side : CubeSub 1 0).thenDo Fin.elim0 := by
    funext axis
    refine Fin.cases ?_ (fun impossible => impossible.elim0) axis
    cases side <;> rfl
  rw [toLine, join_after, weaken_close, same]

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B)

private abbrev stationaryDisplay := displayed stationary (family : SignatureNativeUniverseRoofs.Model B)

private def lineValue : Map (cotensor family 1).family.total (BrownMappingPaths.paths family.family.total) where
  apply {d} point := family.family.total.restrict (asCube family 1 point) (toLine d)
  natural {d e} point sub :=
    (family.family.total.compose (asCube family 1 point) (toLine d) sub.lift).trans
      ((congrArg (family.family.total.restrict (asCube family 1 point)) (toLine_natural sub)).trans
        ((family.family.total.compose _ (extend 1 sub) (toLine e)).symm.trans
          (congrArg (fun value => family.family.total.restrict value (toLine e)) (asCube_restrict family 1 point sub))))

private theorem line_over {d : Nat} (point : (cotensor family 1).family.total.At d) :
    ((lineValue family).apply point).1 = stationary.line point.1 := by
  change B.restrict (B.restrict point.1 (exterior 1 d)) (toLine d) = B.restrict point.1 CubeSub.weaken
  rw [B.compose, toLine, exterior_join]

private def toPath : Map (cotensor family 1).family.total (stationaryDisplay family).total :=
  (SignatureNativeLinePathSpans.nameMap stationary
    (family : SignatureNativeUniverseRoofs.Model B) (cotensor family 1).family.projection (lineValue family)
      (line_over family)).value

theorem toPath_reads {d : Nat} (point : (cotensor family 1).family.total.At d) :
    (trajectory stationary (family : SignatureNativeUniverseRoofs.Model B)).apply ((toPath family).apply point) =
      (lineValue family).apply point :=
  SignatureNativeLinePathSpans.nameMap_trajectory stationary (family : SignatureNativeUniverseRoofs.Model B)
    (cotensor family 1).family.projection (lineValue family) (line_over family) point

private abbrev lineRead := trajectory stationary (family : SignatureNativeUniverseRoofs.Model B)

private theorem block_over {d : Nat} (point : (stationaryDisplay family).total.At d) :
    (family.family.total.restrict ((lineRead family).apply point) (toBlock d)).1 =
      B.restrict point.1 (exterior 1 d) := by
  change B.restrict (B.restrict point.1 CubeSub.weaken) (toBlock d) = _
  rw [B.compose, weaken_block]

private def fromPath : Map (stationaryDisplay family).total (cotensor family 1).family.total where
  apply {d} point :=
    ofCube family 1 point.1 (family.family.total.restrict ((lineRead family).apply point) (toBlock d)) (block_over family point)
  natural {d e} point sub := by
    apply asCube_injective family 1
    rw (config := {transparency := .default}) [← asCube_restrict]
    change family.family.total.restrict (asCube family 1
      (ofCube family 1 point.1 (family.family.total.restrict ((lineRead family).apply point) (toBlock d))
        (block_over family point))) (extend 1 sub) =
      asCube family 1 (ofCube family 1 ((stationaryDisplay family).total.restrict point sub).1
        (family.family.total.restrict ((lineRead family).apply ((stationaryDisplay family).total.restrict point sub)) (toBlock e))
        (block_over family ((stationaryDisplay family).total.restrict point sub)))
    rw [asCube_of, asCube_of, ← (lineRead family).natural]
    let whole : family.family.total.At (d+1) := (lineRead family).apply point
    change family.family.total.restrict (family.family.total.restrict whole (toBlock d)) (extend 1 sub) =
      family.family.total.restrict (family.family.total.restrict whole sub.lift) (toBlock e)
    rw [family.family.total.compose, family.family.total.compose, toBlock_natural]

private theorem fromPath_reads {d : Nat} (point : (stationaryDisplay family).total.At d) :
    asCube family 1 ((fromPath family).apply point) = family.family.total.restrict ((lineRead family).apply point) (toBlock d) :=
  asCube_of family 1 _ _ (block_over family point)

/-- The literal rank-one cotensor and the whole stationary path display
    are isomorphic over the original base, without changing any payload. -/
def chart : Iso (cotensor family 1).family.total (stationaryDisplay family).total where
  forward := toPath family
  backward := fromPath family
  backward_forward point := by
    apply asCube_injective family 1
    rw [fromPath_reads, toPath_reads]
    change family.family.total.restrict (family.family.total.restrict (asCube family 1 point) (toLine _)) (toBlock _) = _
    rw [family.family.total.compose, toLine_toBlock, family.family.total.identity]
  forward_backward point := by
    refine SignatureNativeLinePathSpans.ext stationary (family : SignatureNativeUniverseRoofs.Model B)
      (first := (toPath family).apply ((fromPath family).apply point)) (next := point) rfl ?_
    rw [toPath_reads]
    change family.family.total.restrict (asCube family 1 ((fromPath family).apply point)) (toLine _) = _
    rw [fromPath_reads]
    exact (family.family.total.compose ((lineRead family).apply point) (toBlock _) (toLine _)).trans
      ((congrArg (family.family.total.restrict ((lineRead family).apply point)) (toBlock_toLine _)).trans
        (family.family.total.identity ((lineRead family).apply point)))

theorem evaluate_chart (side : Bool) :
    (chart family).forward.thenMap (SignatureNativeCheckedLoopHomotopy.evaluateFamily family side).value =
      (evaluateFamily family (CubeSub.close side : CubeSub 1 0)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (congrArg (fun map => map.apply ((chart family).forward.apply point))
    (evaluateFamily_trajectory family side)).trans ?_
  change family.family.total.restrict ((lineRead family).apply ((toPath family).apply point)) (CubeSub.close side) =
    family.family.total.restrict (asCube family 1 point) (vertexBlock (CubeSub.close side) d)
  rw [toPath_reads]
  change family.family.total.restrict (family.family.total.restrict (asCube family 1 point) (toLine d)) _ = _
  rw [family.family.total.compose, signed]

def oneUniform (side : Bool) : UniformFillers
    (over := (evaluateFamily family (CubeSub.close side : CubeSub 1 0)).value) Cofibrations.original :=
  UniformFillers.retract (larger := (SignatureNativeCheckedLoopHomotopy.evaluateFamily family side).value)
    { intoDomain := (chart family).forward
      backDomain := (chart family).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare point := congrArg (fun map => map.apply point) (evaluate_chart family side)
      backSquare point := (congrArg (fun map => map.apply ((chart family).backward.apply point))
          (evaluate_chart family side)).symm.trans
        (congrArg (SignatureNativeCheckedLoopHomotopy.evaluateFamily family side).value.apply
          ((chart family).forward_backward point))
      domainCancel := (chart family).backward_forward
      baseCancel _ := rfl }
    (evaluationUniform family side)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensorOnePaths
