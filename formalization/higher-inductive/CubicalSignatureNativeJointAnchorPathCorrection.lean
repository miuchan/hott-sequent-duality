import CubicalSignatureNativeJointAnchorChoice
import CubicalSignatureNativeRelativePathConstantFilling
import CubicalPresheafRepeatedFilling

namespace NatCubical.Glue.Sections.SignatureNativeJointAnchorPathCorrection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization (Apex forget matchLeft)
open SignatureNativeJointAnchorConnector (Connector finalPath)
open SignatureNativeJointAnchorMatching
  (matching matchingKan targetBoundary targetBoundaryKan comparisonEndpoints targetPath target_path_ends matching_path)
open SignatureNativeJointAnchorChoice (anchorKan anchorOver targetOver boundaryKan boundaryOver)
open SignatureNativeRelativePathConstantFilling (StationaryData endpointFiller correction correction_lower)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint)
open BrownMappingPathFibration (relativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)
  (oldKan : Kan Cofibrations.original over) (leftKan : Kan Cofibrations.original leftOver)
  (rightKan : Kan Cofibrations.original rightOver) (uniform : UniformFillers (over := matchLeft left) Cofibrations.original)
  (keepOld : left.Preserves oldKan leftKan)

private abbrev boundaryOperation := boundaryKan left right oldKan leftKan rightKan uniform keepOld
private abbrev shared := DependentSum.composedKan (boundaryOperation left right oldKan leftKan rightKan uniform keepOld)
  (targetBoundaryKan left right rightKan)

variable {d : Nat} (box : Box (anchorOver left right) d) (allowed : Cofibrations.original.allows box.extent)

abbrev targetBox : Box (targetOver left right) d :=
  DependentSum.firstBox (first := targetOver left right) (second := matching left right) box

abbrev boundaryBox : Box (boundaryOver left right) d :=
  DependentSum.firstBox (first := boundaryOver left right) (second := targetBoundary left right) (targetBox left right box)

private abbrev pathFamily := (relativeEndsMap rightOver).pullbackFamilyMap (comparisonEndpoints left right)

/-- Retain the actual cap and whole tubes of the comparison path, over
    the full boundary trajectory chosen by the first composition. -/
def relativeBox : Box (relativeEndsMap rightOver) d :=
  (pathFamily left right).mapBox (DependentSum.secondBox
    (boundaryOperation left right oldKan leftKan rightKan uniform keepOld) (targetBox left right box) allowed)

private theorem secondBox_congr {I X Y : Context.{u}} {first : Map X I} {second : Map Y X}
    (kan : Kan Cofibrations.original first) {e : Nat} {before after : Box (second.thenMap first) e}
    (initial : Cofibrations.original.allows before.extent) (next : Cofibrations.original.allows after.extent)
    (reads : before = after) :
    DependentSum.secondBox kan before initial = DependentSum.secondBox kan after next := by
  cases reads
  rfl

/-- Restriction of the joint request commutes with its actual path box,
    including the full chosen boundary trajectory. -/
theorem relativeBox_pull {e : Nat} (sub : CubeSub d e) (next : Box (anchorOver left right) e)
    (nextAllowed : Cofibrations.original.allows next.extent) (reads : box.pull sub = next) :
    (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed).pull sub =
      relativeBox left right oldKan leftKan rightKan uniform keepOld next nextAllowed := by
  let operation := boundaryOperation left right oldKan leftKan rightKan uniform keepOld
  let project := DependentSum.projectsFirst (targetOver left right) (matching left right)
  have targets : (targetBox left right box).pull sub = targetBox left right next :=
    (project.mapBox_pull box sub).trans (congrArg project.mapBox reads)
  have second : (DependentSum.secondBox operation (targetBox left right box) allowed).pull sub =
      DependentSum.secondBox operation (targetBox left right next) nextAllowed := by
    exact (DependentSum.secondBox_pull operation (targetBox left right box) allowed sub).trans
      (secondBox_congr operation (Cofibrations.original.pull allowed sub) nextAllowed targets)
  exact ((pathFamily left right).mapBox_pull
    (DependentSum.secondBox operation (targetBox left right box) allowed) sub).trans
    (congrArg (pathFamily left right).mapBox second)

/-- The comparison path in the real joint-anchor composition is the
    exact standard relative path output for this request. -/
theorem comparison_read :
    (finalPath left right).apply ((anchorKan left right oldKan leftKan rightKan uniform keepOld).compose box allowed) =
      (relativeEndsKan rightOver rightKan).compose
        (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed) allowed := by
  have fromAnchor := DependentSum.projectsFirst_preserves
    (shared left right oldKan leftKan rightKan uniform keepOld) (matchingKan left right uniform.kan rightKan) box allowed
  have fromTarget := ((relativeEndsMap rightOver).pullbackLift (comparisonEndpoints left right)).liftKan_preserves
    (relativeEndsKan rightOver rightKan)
    (DependentSum.secondBox (boundaryOperation left right oldKan leftKan rightKan uniform keepOld) (targetBox left right box) allowed)
    allowed
  exact (congrArg (targetPath left right).apply fromAnchor).trans fromTarget

theorem boundary_repeats (clock : CubeSub d (d+1)) (repeats : box.fillingBox = box.pull clock) :
    (boundaryBox left right box).fillingBox = (boundaryBox left right box).pull clock :=
  (DependentSum.projectsFirst (boundaryOver left right) (targetBoundary left right)).mapBox_repeats clock
    ((DependentSum.projectsFirst (targetOver left right) (matching left right)).mapBox_repeats clock repeats)

abbrev upperBoundary := (boundaryOperation left right oldKan leftKan rightKan uniform keepOld).compose
  (boundaryBox left right box) allowed

theorem boundary_output_read :
    ((matching left right).thenMap (targetBoundary left right)).apply
      ((anchorKan left right oldKan leftKan rightKan uniform keepOld).compose box allowed) =
    upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed := by
  have fromAnchor := DependentSum.projectsFirst_preserves
    (shared left right oldKan leftKan rightKan uniform keepOld) (matchingKan left right uniform.kan rightKan) box allowed
  have fromTarget := DependentSum.projectsFirst_preserves
    (boundaryOperation left right oldKan leftKan rightKan uniform keepOld) (targetBoundaryKan left right rightKan)
    (targetBox left right box) allowed
  exact (congrArg (targetBoundary left right).apply fromAnchor).trans fromTarget

theorem path_end_reads {e : Nat} (p : (Connector left right).At e) (side : Bool) :
    (endpoint R side).apply ((finalPath left right).apply p) =
      ((comparisonEndpoints left right).apply
        (((matching left right).thenMap (targetBoundary left right)).apply p)).point side := by
  have readPath := congrArg (fun f => f.apply p) (matching_path left right)
  have readEnd := congrArg (fun f => (f.apply ((matching left right).apply p)).point side)
    (target_path_ends left right)
  exact (congrArg (endpoint R side).apply readPath.symm).trans readEnd

/-- Coincidence of the two exact upper outputs of a repeated-filling
    box implies coincidence of both prescribed whole endpoint fillers. -/
theorem endpoints_agree (clock : CubeSub d (d+1)) (repeats : box.fillingBox = box.pull clock)
    (same : ((comparisonEndpoints left right).apply
        (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point true =
      ((comparisonEndpoints left right).apply
        (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point false) :
    (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed).parameter.point true =
      (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed).parameter.point false := by
  let operation := boundaryOperation left right oldKan leftKan rightKan uniform keepOld
  let endpoints := comparisonEndpoints left right
  let boundary := boundaryBox left right box
  change (endpoints.apply (operation.cchmFilling.fill boundary allowed)).point true =
    (endpoints.apply (operation.cchmFilling.fill boundary allowed)).point false
  rw [operation.fill_eq_restrict_of_fillingBox boundary allowed clock (boundary_repeats left right box clock repeats),
    ← endpoints.natural]
  exact congrArg (fun value => R.restrict value clock) same

private theorem base_stationary :
    (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed).parameter.named =
    B.restrict (SignatureNativeRelativePathConstantFilling.lowerBox rightOver
      (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed)).parameter CubeSub.weaken := by
  let input := (boundaryOperation left right oldKan leftKan rightKan uniform keepOld).cchmFilling.fill
    (boundaryBox left right box) allowed
  let p := ((forget right).thenMap (over.thenMap rightBase)).apply input.val.1
  change B.restrict p CubeSub.weaken =
    B.restrict (B.restrict (B.restrict p CubeSub.weaken) (CubeSub.close false)) CubeSub.weaken
  rw [restrict_weaken_close]

variable
  (cap : (constant R).apply ((endpoint R false).apply ((finalPath left right).apply box.cap)) =
    (finalPath left right).apply box.cap)
  (tube : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    (constant R).apply ((endpoint R false).apply ((finalPath left right).apply (box.side.value sub active))) =
      (finalPath left right).apply (box.side.value sub active))
  (clock : CubeSub d (d+1)) (repeats : box.fillingBox = box.pull clock)
  (same : ((comparisonEndpoints left right).apply
      (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point true =
    ((comparisonEndpoints left right).apply
      (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point false)

include cap tube clock repeats same in
theorem stationaryData :
    StationaryData rightOver (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed)
      (endpointFiller rightOver (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed)) where
  cap := cap
  tube := tube
  endpoint side := by
    cases side
    · rfl
    · exact endpoints_agree left right oldKan leftKan rightKan uniform keepOld box allowed clock repeats same
  base := base_stationary left right oldKan leftKan rightKan uniform keepOld box allowed

/-- A canonical path from the actual chosen comparison to the
    stationary path, with both prescribed endpoints fixed. -/
def comparisonCorrection : (paths R).At (d+1) :=
  correction rightOver (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed)
    (endpointFiller rightOver (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed))
    (stationaryData left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same) rightKan allowed

theorem correction_starts :
    (paths R).restrict
      (comparisonCorrection left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same)
      (CubeSub.close false) =
      (finalPath left right).apply ((anchorKan left right oldKan leftKan rightKan uniform keepOld).compose box allowed) :=
  (correction_lower _ _ _ _ _ _).trans (comparison_read left right oldKan leftKan rightKan uniform keepOld box allowed).symm

theorem request_upper :
    (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed).upper =
      (comparisonEndpoints left right).apply (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed) := by
  let endpoints := comparisonEndpoints left right
  let operation := boundaryOperation left right oldKan leftKan rightKan uniform keepOld
  let first := boundaryBox left right box
  change (relativeEnds rightOver).restrict (endpoints.apply (operation.cchmFilling.fill first allowed)) (CubeSub.close true) = _
  exact (endpoints.natural _ _).trans (congrArg endpoints.apply (operation.cchmFilling.upper first allowed))

theorem correction_ends :
    (paths R).restrict
      (comparisonCorrection left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same)
      (CubeSub.close true) =
    (constant R).apply (((comparisonEndpoints left right).apply
      (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point false) := by
  have reads := SignatureNativeRelativePathConstantFilling.correction_upper rightOver
    (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed)
    (endpointFiller rightOver (relativeBox left right oldKan leftKan rightKan uniform keepOld box allowed))
    (stationaryData left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same) rightKan allowed
  exact reads.trans (congrArg (fun value => (constant R).apply (value.point false))
    (request_upper left right oldKan leftKan rightKan uniform keepOld box allowed))

theorem correction_fixes_both (side : Bool) :
    (endpoint R side).apply
      (comparisonCorrection left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same) =
    R.restrict (((comparisonEndpoints left right).apply
      (upperBoundary left right oldKan leftKan rightKan uniform keepOld box allowed)).point side) CubeSub.weaken :=
  (SignatureNativeRelativePathConstantFilling.correction_fixes_endpoint _ _ _ _ _ _ side).trans
    (congrArg (fun value => R.restrict (value.point side) CubeSub.weaken)
      (request_upper left right oldKan leftKan rightKan uniform keepOld box allowed))

theorem correction_on_guard {e : Nat} (sub : CubeSub d e) (active : box.extent.holds sub) :
    (paths R).restrict
      (comparisonCorrection left right oldKan leftKan rightKan uniform keepOld box allowed cap tube clock repeats same) sub.lift =
    (constant (paths R)).apply ((paths R).restrict ((finalPath left right).apply (box.side.value sub active)) (CubeSub.close true)) :=
  SignatureNativeRelativePathConstantFilling.correction_on_side _ _ _ _ _ _ sub active

end

end NatCubical.Glue.Sections.SignatureNativeJointAnchorPathCorrection
