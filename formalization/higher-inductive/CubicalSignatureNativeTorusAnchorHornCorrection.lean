import CubicalSignatureNativeJointAnchorPathCorrection
import CubicalSignatureNativeTorusHornWallReads

namespace NatCubical.Glue.Sections.SignatureNativeTorusAnchorHornCorrection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusCheckedHornNames (selected wedgeMap)
open SignatureNativeTorusHornFillerTrajectories (clock repeats)
open SignatureNativeTorusHornReads (ambientBox ambientRead ambientAllowed agree_iff)
open SignatureNativeTorusHornWallReads (cap_read tube_read)
open SignatureNativeTorusHornRequestImage (ambientBox_pull)
open SignatureNativeRelativePathConstantFilling (StationaryData endpointFiller endpoint_correction_pull)
open SignatureNativeJointMappingPathFactorization (matchLeft)
open SignatureNativeJointAnchorConnector (Connector finalPath)
open SignatureNativeJointAnchorMatching (comparisonEndpoints)
open SignatureNativeJointAnchorChoice (anchorKan anchorOver)
open SignatureNativeJointAnchorPathCorrection
  (comparisonCorrection upperBoundary boundary_output_read path_end_reads correction_starts correction_ends relativeBox_pull
    correction_fixes_both correction_on_guard stationaryData relativeBox)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
  {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)
  (oldKan : Kan Cofibrations.original over) (leftKan : Kan Cofibrations.original leftOver)
  (rightKan : Kan Cofibrations.original rightOver) (uniform : UniformFillers (over := matchLeft left) Cofibrations.original)
  (keepOld : left.Preserves oldKan leftKan)
  {change : Map scope.total Q} (chart : FamilyMap (data reader).over (anchorOver left right) change)
  (chosen : chart.Preserves (ambient reader) (anchorKan left right oldKan leftKan rightKan uniform keepOld))

abbrev pathRead := chart.value.thenMap (finalPath left right)
abbrev atEnd (side : Bool) := (pathRead reader left right chart).thenMap (endpoint R side)

variable
  (held : (wedgeMap reader).thenMap (pathRead reader left right chart) =
    (wedgeMap reader).thenMap ((atEnd reader left right chart false).thenMap (constant R)))
  (ends : (selected reader).thenMap (atEnd reader left right chart true) =
    (selected reader).thenMap (atEnd reader left right chart false))

private abbrev rawBox (order : Bool) {d : Nat} (point : scope.total.At d) :=
  chart.mapBox (ambientBox reader order point)

include held in
private theorem stationary_on_wedge_read {d : Nat} {cube : (data reader).total.At d}
    (fromWedge : ∃ point, cube = (wedgeMap reader).apply point) :
    (constant R).apply ((atEnd reader left right chart false).apply cube) = (pathRead reader left right chart).apply cube := by
  obtain ⟨point, rfl⟩ := fromWedge
  exact (congrArg (fun map => map.apply point) held).symm

include held in
private theorem rawTube (order : Bool) {d : Nat} (point : scope.total.At d)
    {e : Nat} (sub : CubeSub (d+2) e) (active : (ambientBox reader order point).extent.holds sub) :
    (constant R).apply ((endpoint R false).apply
      ((finalPath left right).apply ((rawBox reader left right chart order point).side.value sub active))) =
    (finalPath left right).apply ((rawBox reader left right chart order point).side.value sub active) :=
  stationary_on_wedge_read reader left right chart held (tube_read reader order point sub active)

include chosen in
private theorem actual_endpoint_read (order side : Bool) {d : Nat} (point : scope.total.At d) :
    let B := rawBox reader left right chart order point
    let output := upperBoundary left right oldKan leftKan rightKan uniform keepOld B (ambientAllowed reader order point)
    ((comparisonEndpoints left right).apply output).point side =
      (atEnd reader left right chart side).apply (ambientRead reader order point) := by
  let B := rawBox reader left right chart order point
  let allowed := ambientAllowed reader order point
  let output := (anchorKan left right oldKan leftKan rightKan uniform keepOld).compose B allowed
  refine (congrArg (fun value => ((comparisonEndpoints left right).apply value).point side)
    (boundary_output_read left right oldKan leftKan rightKan uniform keepOld B allowed).symm).trans ?_
  exact (path_end_reads left right output side).symm.trans
    (congrArg ((finalPath left right).thenMap (endpoint R side)).apply (chosen (ambientBox reader order point) allowed).symm)

include chosen ends in
private theorem actual_ends (order : Bool) {d : Nat} (point : scope.total.At d) :
    let B := rawBox reader left right chart order point
    let output := upperBoundary left right oldKan leftKan rightKan uniform keepOld B (ambientAllowed reader order point)
    ((comparisonEndpoints left right).apply output).point true =
      ((comparisonEndpoints left right).apply output).point false := by
  have read side := actual_endpoint_read reader left right oldKan leftKan rightKan uniform keepOld chart chosen order side point
  have same := ((agree_iff reader (atEnd reader left right chart true) (atEnd reader left right chart false)).mp ends).2 order point
  exact (read true).trans (same.trans (read false).symm)

include chosen held ends in
theorem actualData (order : Bool) {d : Nat} (point : scope.total.At d) :
    let box := relativeBox left right oldKan leftKan rightKan uniform keepOld
      (rawBox reader left right chart order point) (ambientAllowed reader order point)
    StationaryData rightOver box (endpointFiller rightOver box) :=
  stationaryData left right oldKan leftKan rightKan uniform keepOld
    (rawBox reader left right chart order point) (ambientAllowed reader order point)
    (stationary_on_wedge_read reader left right chart held (cap_read reader order point))
    (rawTube reader left right chart held order point)
    (clock d) (chart.mapBox_repeats (clock d) (repeats reader order point))
    (actual_ends reader left right oldKan leftKan rightKan uniform keepOld chart chosen ends order point)

/-- The two actual expanded J outputs admit a comparison to their
    constant paths, over both prescribed endpoints of the right leg. -/
def actualCorrection (order : Bool) {d : Nat} (point : scope.total.At d) : (paths R).At (((d+1)+1)+1) :=
  comparisonCorrection left right oldKan leftKan rightKan uniform keepOld
    (rawBox reader left right chart order point) (ambientAllowed reader order point)
    (stationary_on_wedge_read reader left right chart held (cap_read reader order point))
    (rawTube reader left right chart held order point)
    (clock d) (chart.mapBox_repeats (clock d) (repeats reader order point))
    (actual_ends reader left right oldKan leftKan rightKan uniform keepOld chart chosen ends order point)

private abbrev correct (order : Bool) {d : Nat} (point : scope.total.At d) :=
  actualCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order point

/-- The source is the complete comparison path of the checker output. -/
theorem actual_start (order : Bool) {d : Nat} (point : scope.total.At d) :
    (paths R).restrict (correct reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order point)
      (CubeSub.close false) = (pathRead reader left right chart).apply (ambientRead reader order point) :=
  (correction_starts _ _ _ _ _ _ _ _ _ _ (rawTube reader left right chart held order point) _ _ _).trans
    (congrArg (finalPath left right).apply (chosen (ambientBox reader order point) (ambientAllowed reader order point)).symm)

/-- The upper end is constant at the exact endpoint of the original
    checker output, with its whole exterior family retained. -/
theorem actual_end (order : Bool) {d : Nat} (point : scope.total.At d) :
    (paths R).restrict (correct reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order point)
      (CubeSub.close true) =
      (constant R).apply ((atEnd reader left right chart false).apply (ambientRead reader order point)) := by
  have actual := actual_endpoint_read reader left right oldKan leftKan rightKan uniform keepOld chart chosen order false point
  exact (correction_ends _ _ _ _ _ _ _ _ _ _ (rawTube reader left right chart held order point) _ _ _).trans
    (congrArg (constant R).apply actual)

/-- The correction holds every active original tube fixed. -/
theorem actual_side (order : Bool) {d e : Nat} (point : scope.total.At d) (sub : CubeSub (d+2) e)
    (active : (ambientBox reader order point).extent.holds sub) :
    (paths R).restrict (correct reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order point) sub.lift =
      (constant (paths R)).apply ((paths R).restrict
        ((pathRead reader left right chart).apply ((ambientBox reader order point).side.value sub active)) (CubeSub.close true)) :=
  correction_on_guard _ _ _ _ _ _ _ _ _ _ (rawTube reader left right chart held order point) _ _ _ sub active

/-- The correction retains all mixed exterior substitutions of the
    actual selected J output. -/
theorem actual_natural (order : Bool) {d e : Nat} (point : scope.total.At d) (sub : CubeSub d e) :
    (paths R).restrict (correct reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order point)
      sub.lift.lift.lift =
    correct reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends order
      (scope.total.restrict point sub) := by
  let next := scope.total.restrict point sub
  let firstBox := rawBox reader left right chart order point
  let nextBox := rawBox reader left right chart order next
  have sourceReads : firstBox.pull sub.lift.lift = nextBox :=
    (chart.mapBox_pull (ambientBox reader order point) sub.lift.lift).trans
      (congrArg chart.mapBox (ambientBox_pull reader order point sub))
  have requestReads := relativeBox_pull left right oldKan leftKan rightKan uniform keepOld
    firstBox (ambientAllowed reader order point) sub.lift.lift nextBox (ambientAllowed reader order next) sourceReads
  simp only [correct, actualCorrection, comparisonCorrection]
  exact endpoint_correction_pull _ _ _ _ _ _ _ _ sub.lift.lift requestReads

end

end NatCubical.Glue.Sections.SignatureNativeTorusAnchorHornCorrection
