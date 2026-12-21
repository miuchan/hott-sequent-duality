import CubicalSignatureNativeTorusHornReads
import CubicalPresheafPathRepeatedFilling

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornFillerTrajectories

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead agree_iff)
open SignatureNativeTorusCheckedHornNames (selected)
open SignatureIdentityCompiler (Context)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

/-- The extra filling axis meets the existing filling axis, leaving the
    independent path axis of the checked J output in place. -/
abbrev clock (d : Nat) : CubeSub ((d+1)+1) (((d+1)+1)+1) :=
  (Connection.diagonal d).lift.thenDo (swapFresh (d+1))

theorem repeats (order : Bool) {d : Nat} (point : scope.total.At d) :
    (ambientBox reader order point).fillingBox = (ambientBox reader order point).pull (clock d) :=
  PathLine.compositionBox_fillingBox_twice _ _

/-- The whole filler of the original expanded J box is determined by
    its chosen composite, with no comparison of arbitrary Kan choices. -/
theorem fill_reads (order : Bool) {d : Nat} (point : scope.total.At d) :
    (ambient reader).cchmFilling.fill (ambientBox reader order point) (ambientAllowed reader order point) =
      (data reader).total.restrict (ambientRead reader order point) (clock d) :=
  (ambient reader).fill_eq_restrict_of_fillingBox _ _ _ (repeats reader order point)

variable {T : Context.{u}} (first other : Map (data reader).total T)

/-- Agreement on the whole selected seed includes agreement on the
    complete filling trajectories of its two original J boxes. -/
theorem seed_agreement_fills
    (same : (selected reader).thenMap first = (selected reader).thenMap other)
    (order : Bool) {d : Nat} (point : scope.total.At d) :
    first.apply ((ambient reader).cchmFilling.fill (ambientBox reader order point) (ambientAllowed reader order point)) =
      other.apply ((ambient reader).cchmFilling.fill (ambientBox reader order point) (ambientAllowed reader order point)) := by
  have output := ((agree_iff reader first other).mp same).2 order point
  rw [fill_reads, ← first.natural, ← other.natural, output]

variable {E Q : Context.{u}} {over : Map E Q} {change : Map scope.total Q}
  (move : FamilyMap (data reader).over over change) (targetKan : Kan Cofibrations.original over)

/-- Preserving this specified J computation preserves its entire filling
    trajectory, even for maps with no condition on other compositions. -/
theorem map_fill (order : Bool) {d : Nat} (point : scope.total.At d)
    (reads : move.value.apply (ambientRead reader order point) =
      targetKan.compose (move.mapBox (ambientBox reader order point)) (ambientAllowed reader order point)) :
    move.value.apply ((ambient reader).cchmFilling.fill (ambientBox reader order point) (ambientAllowed reader order point)) =
      targetKan.cchmFilling.fill (move.mapBox (ambientBox reader order point)) (ambientAllowed reader order point) :=
  move.preserves_filling_of_compose (ambient reader) targetKan _ _ (repeats reader order point) reads

end

end NatCubical.Glue.Sections.SignatureNativeTorusHornFillerTrajectories
