import CubicalSignatureNativeKanGraphFactorization
import CubicalSignatureNativeTorusHornFillerTrajectories
import CubicalSignatureNativeTorusHornClockExterior

namespace NatCubical.Glue.Sections.SignatureNativeTorusGraphHornComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop basedArgument motive)
open SignatureNativeTorusMotiveFiller (line)
open BasedIdentity (PointedFamily Motive)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead ambientBox_not_full)
open SignatureNativeTorusHornFillerTrajectories (map_fill)
open SignatureNativeKanGraphFactorization (Pair graph left right Total factorKan seedFamily insertSeed copied_box_off_seed
  known_path known_path_lower known_path_upper known_path_side known_path_over known_path_pull known_path_equal)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
  {T B : Context.{u}} {over : Map T B} {base : Map scope.total B}
  (move : FamilyMap (data reader).over over base) (targetKan : Kan Cofibrations.original over)

variable (order : Bool) {d : Nat} (point : scope.total.At d)

/-- The stock graph completion chooses a fresh cell at the actual
    expanded J request, so this output is outside the old graph name. -/
theorem copied_horn_off_seed (old : (data reader).total.At ((d+1)+1)) :
    (factorKan move (ambient reader) targetKan).compose
      ((seedFamily move).mapBox (ambientBox reader order point)) (ambientAllowed reader order point) ≠
      (insertSeed move).apply old :=
  copied_box_off_seed move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (ambientBox_not_full reader order point) old

variable (reads : move.value.apply (ambientRead reader order point) =
  targetKan.compose (move.mapBox (ambientBox reader order point)) (ambientAllowed reader order point))

include reads in
private theorem whole_read :
    move.value.apply ((ambient reader).cchmFilling.fill (ambientBox reader order point)
      (ambientAllowed reader order point)) =
    targetKan.cchmFilling.fill (move.mapBox (ambientBox reader order point))
      (ambientAllowed reader order point) :=
  map_fill reader move targetKan order point reads

/-- At an actual checked J box, agreement of the known selected
    output gives a relative comparison to its copied graph value.
    No preservation test on other Kan requests is needed. -/
def compare : (Total move).At (((d+1)+1)+1) :=
  known_path move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads)

theorem compare_lower :
    (Total move).restrict (compare reader move targetKan order point reads) (CubeSub.close false) =
    (factorKan move (ambient reader) targetKan).compose
      ((seedFamily move).mapBox (ambientBox reader order point)) (ambientAllowed reader order point) :=
  known_path_lower move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads)

theorem compare_upper :
    (Total move).restrict (compare reader move targetKan order point reads) (CubeSub.close true) =
      (insertSeed move).apply (ambientRead reader order point) :=
  known_path_upper move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads)

theorem compare_side {e : Nat} (probe : CubeSub ((d+1)+1) e)
    (active : (ambientBox reader order point).extent.holds probe) :
    (Total move).restrict (compare reader move targetKan order point reads) probe.lift =
      (((seedFamily move).mapBox (ambientBox reader order point)).side.endpoint true).constantWall.value probe active :=
  known_path_side move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads) probe active

/-- The whole comparison has the old J output as a constant left
    image. This is a statement about the full extra clock. -/
theorem compare_left :
    (left move).value.apply (compare reader move targetKan order point reads) =
      (data reader).total.restrict (ambientRead reader order point) CubeSub.weaken :=
  (congrArg (fun pair : (Pair (sourceOver := (data reader).over) (targetOver := over) (base := base)).At _ =>
    pair.val.1) (known_path_over move (ambient reader) targetKan (ambientBox reader order point)
      (ambientAllowed reader order point) (whole_read reader move targetKan order point reads))).trans
    ((over.pullbackProjection ((data reader).over.thenMap base)).natural
      ((graph move).apply (ambientRead reader order point)) CubeSub.weaken).symm

/-- The right image is the constant actual target computation on the
    copied J request, even though other requests may not be preserved. -/
theorem compare_right :
    (right move).value.apply (compare reader move targetKan order point reads) =
      T.restrict (targetKan.compose (move.mapBox (ambientBox reader order point))
        (ambientAllowed reader order point)) CubeSub.weaken :=
  (congrArg (fun pair : (Pair (sourceOver := (data reader).over) (targetOver := over) (base := base)).At _ =>
    pair.val.2) (known_path_over move (ambient reader) targetKan (ambientBox reader order point)
      (ambientAllowed reader order point) (whole_read reader move targetKan order point reads))).trans
    (((over.pullbackForget ((data reader).over.thenMap base)).natural
      ((graph move).apply (ambientRead reader order point)) CubeSub.weaken).symm.trans
      (congrArg (fun cube => T.restrict cube CubeSub.weaken) reads))

theorem ambient_box_pull {e : Nat} (sub : CubeSub d e) :
    (ambientBox reader order point).pull sub.lift.lift =
      ambientBox reader order (scope.total.restrict point sub) := by
  have argument : (data reader).based.restrict (basedArgument reader order point) sub =
      basedArgument reader order (scope.total.restrict point sub) :=
    PointedFamily.Based.equal rfl ((loop reader (!order)).natural point sub)
  let old := basedArgument reader order point
  let display := line (data reader) (loop reader order)
  let opened := motive reader order
  have moved : ((opened.box old).fillingBox).pull sub.lift =
      (opened.box (basedArgument reader order (scope.total.restrict point sub))).fillingBox :=
    (Box.fillingBox_pull (opened.box old) sub).trans
      (congrArg Box.fillingBox ((opened.box_pull old sub).trans (congrArg opened.box argument)))
  exact (display.compositionBox_pull (opened.box old).fillingBox sub.lift).trans
    (congrArg display.compositionBox moved)

/-- The known comparison keeps both horn axes and the comparison axis
    through arbitrary mixed exterior restrictions. -/
theorem compare_natural {e : Nat} (sub : CubeSub d e)
    (nextReads : move.value.apply (ambientRead reader order (scope.total.restrict point sub)) =
      targetKan.compose (move.mapBox (ambientBox reader order (scope.total.restrict point sub)))
        (ambientAllowed reader order (scope.total.restrict point sub))) :
    (Total move).restrict (compare reader move targetKan order point reads) sub.lift.lift.lift =
      compare reader move targetKan order (scope.total.restrict point sub) nextReads :=
  (known_path_pull move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads) sub.lift.lift).trans
    (known_path_equal move (ambient reader) targetKan _ _ _ (ambient_box_pull reader order point sub)
      (ambientAllowed reader order (scope.total.restrict point sub))
      (whole_read reader move targetKan order (scope.total.restrict point sub) nextReads))

/-- The complete comparison itself respects the same structural
    horn-clock quotient as the two chosen outputs. -/
theorem compare_squeeze :
    (Total move).restrict (compare reader move targetKan order point reads)
      (SignatureNativeTorusHornClockExterior.squeeze d).lift =
      compare reader move targetKan order point reads :=
  (known_path_pull move (ambient reader) targetKan (ambientBox reader order point)
    (ambientAllowed reader order point) (whole_read reader move targetKan order point reads)
      (SignatureNativeTorusHornClockExterior.squeeze d)).trans
    (known_path_equal move (ambient reader) targetKan _ _ _
      (SignatureNativeTorusHornClockExterior.box_invariant reader order point)
      (ambientAllowed reader order point) (whole_read reader move targetKan order point reads))

end
end NatCubical.Glue.Sections.SignatureNativeTorusGraphHornComparison
