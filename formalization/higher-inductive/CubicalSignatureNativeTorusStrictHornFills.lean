import CubicalSignatureNativeTorusHornRequestTransport
import CubicalSignatureNativeTorusHornFillerTrajectories

namespace NatCubical.Glue.Sections.SignatureNativeTorusStrictHornFills

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornReads (ambientBox ambientRead ambientAllowed selected_iff)
open SignatureNativeTorusCheckedHornNames (selected)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusHornFillerTrajectories (map_fill)
open SignatureNativeTorusHornRequestTransport (reads_of_wedge ambientBox_map)

universe u

variable {firstHost nextHost : Host.{u}} {firstScope nextScope : Scope.{u}}
  (first : PrefixRead firstHost firstScope) (next : PrefixRead nextHost nextScope)
  {change : Map firstScope.total nextScope.total} (move : FamilyMap (data first).over (data next).over change)
  (chosen : (selected first).thenMap move.value = (tensor (Map.identityMap FilledWedge.{u}) change).thenMap (selected next))

include chosen in
private theorem maps_box (side : Bool) {d : Nat} (point : firstScope.total.At d) :
    move.mapBox (ambientBox first side point) = ambientBox next side (change.apply point) :=
  ambientBox_map first next move (reads_of_wedge first next move ((selected_iff first next change move.value).mp chosen).1) side point

private theorem fill_ext {A B : Presheaf.{u+1}} {over : Map A B} (kan : Kan Cofibrations.original over)
    {d : Nat} {first next : Box over d} (same : first = next)
    (firstAllowed : Cofibrations.original.allows first.extent) (nextAllowed : Cofibrations.original.allows next.extent) :
    kan.cchmFilling.fill first firstAllowed = kan.cchmFilling.fill next nextAllowed := by
  cases same
  rfl

include chosen in
/-- Preserving the actual named seeds alone transports both full
    filling trajectories of their original J boxes. -/
theorem fill_preserves (side : Bool) {d : Nat} (point : firstScope.total.At d) :
    move.value.apply ((ambient first).cchmFilling.fill (ambientBox first side point) (ambientAllowed first side point)) =
      (ambient next).cchmFilling.fill (ambientBox next side (change.apply point)) (ambientAllowed next side (change.apply point)) := by
  let image := maps_box first next move chosen side point
  have output := ((selected_iff first next change move.value).mp chosen).2 side point
  have named : move.value.apply (ambientRead first side point) =
      (ambient next).compose (move.mapBox (ambientBox first side point)) (ambientAllowed first side point) :=
    output.trans ((ambient next).compose_equal image _ _).symm
  exact (map_fill first move (ambient next) side point named).trans
    (fill_ext (ambient next) image (ambientAllowed first side point) (ambientAllowed next side (change.apply point)))

end NatCubical.Glue.Sections.SignatureNativeTorusStrictHornFills
