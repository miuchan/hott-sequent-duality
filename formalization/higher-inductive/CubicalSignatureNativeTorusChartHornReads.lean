import CubicalSignatureNativeTorusHornRequestTransport

namespace NatCubical.Glue.Sections.SignatureNativeTorusChartHornReads

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead selected_iff)
open SignatureNativeTorusHornRequestTransport (reads_of_wedge ambientBox_map)
open SignatureNativeTorusCheckedHornNames (wedgeMap selected)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRawTorusProduct (Wedge)

universe u

private theorem mapBox_congr {A B I J : Presheaf.{u+1}} {source : Map A I} {target : Map B J}
    {first next : Map I J} {f : FamilyMap source target first} {g : FamilyMap source target next}
    (indices : first = next) (values : f.value = g.value) {d : Nat} (box : Box source d) :
    f.mapBox box = g.mapBox box := by
  cases indices
  have same : f = g := FamilyMap.equal_of_value_eq fun value => congrArg (fun map => map.apply value) values
  exact congrArg (fun map : FamilyMap source target first => map.mapBox box) same

variable {firstHost nextHost : Host.{u}} {firstScope nextScope : Scope.{u}}
  (first : PrefixRead firstHost firstScope) (next : PrefixRead nextHost nextScope)
  {change : Map firstScope.total nextScope.total} (lexical : FamilyMap (data first).over (data next).over change)
  {E F I J : Presheaf.{u+1}} {source : Map E I} {target : Map F J}
  {sourceIndex : Map firstScope.total I} {targetIndex : Map nextScope.total J} {changeIndex : Map I J}
  (readSource : FamilyMap (data first).over source sourceIndex)
  (readTarget : FamilyMap (data next).over target targetIndex)
  (physical : FamilyMap source target changeIndex)

variable (indices : sourceIndex.thenMap changeIndex = change.thenMap targetIndex)
  (values : readSource.value.thenMap physical.value = lexical.value.thenMap readTarget.value)
  (wedge : (wedgeMap first).thenMap lexical.value =
    (tensor (Map.identityMap Wedge.{u}) change).thenMap (wedgeMap next))

include indices values wedge in
/-- The physical refinement carries each of the two lexical J requests
    exactly to the target request in its own chart. -/
theorem box_image (order : Bool) {d : Nat} (point : firstScope.total.At d) :
    physical.mapBox (readSource.mapBox (ambientBox first order point)) =
      readTarget.mapBox (ambientBox next order (change.apply point)) := by
  let box := ambientBox first order point
  exact (FamilyMap.mapBox_then readSource physical box).trans
    ((mapBox_congr indices values box).trans
      ((FamilyMap.mapBox_then lexical readTarget box).symm.trans
        (congrArg readTarget.mapBox (ambientBox_map first next lexical
          (reads_of_wedge first next lexical wedge) order point))))

variable (sourceKan : Kan Cofibrations.original source) (targetKan : Kan Cofibrations.original target)
  (sourceReads : readSource.Preserves (ambient first) sourceKan)
  (targetReads : readTarget.Preserves (ambient next) targetKan)

include indices values wedge sourceReads targetReads in
/-- For these actual named boxes the full output comparison can be proved
    on the physical Kan families. Only the two chart maps preserve every
    chosen operation. -/
theorem compare_output (order : Bool) {d : Nat} (point : firstScope.total.At d) :
    let box := readSource.mapBox (ambientBox first order point)
    let ok := ambientAllowed first order point
    (physical.value.apply (sourceKan.compose box ok) =
        targetKan.compose (physical.mapBox box) ok) ↔
      readTarget.value.apply (lexical.value.apply (ambientRead first order point)) =
        readTarget.value.apply (ambientRead next order (change.apply point)) := by
  dsimp only
  have sourceValue := sourceReads (ambientBox first order point) (ambientAllowed first order point)
  have into := targetReads (ambientBox next order (change.apply point)) (ambientAllowed next order (change.apply point))
  have across := congrArg (fun map : Map (data first).total F => map.apply (ambientRead first order point)) values
  have left := (congrArg physical.value.apply sourceValue).symm.trans across
  have right := (targetKan.compose_equal
    (box_image first next lexical readSource readTarget physical indices values wedge order point)
    (ambientAllowed first order point) (ambientAllowed next order (change.apply point))).trans into.symm
  rw [left, right]
  rfl

include indices values wedge sourceReads targetReads in
/-- Preserving the wedge and composing correctly at the two physical
    requests suffice to preserve the whole lexical selected torus seed. -/
theorem selected_of_physical
    (faithful : ∀ d, Function.Injective (@readTarget.value.apply d))
    (keeps : ∀ order {d : Nat} (point : firstScope.total.At d),
      let box := readSource.mapBox (ambientBox first order point)
      physical.value.apply (sourceKan.compose box (ambientAllowed first order point)) =
        targetKan.compose (physical.mapBox box) (ambientAllowed first order point)) :
    (selected first).thenMap lexical.value =
      (tensor (Map.identityMap FilledWedge.{u}) change).thenMap (selected next) :=
  (selected_iff first next change lexical.value).mpr ⟨wedge, by
    intro order d point
    exact faithful _ ((compare_output first next lexical readSource readTarget physical indices values wedge
      sourceKan targetKan sourceReads targetReads order point).mp (keeps order point))⟩

end NatCubical.Glue.Sections.SignatureNativeTorusChartHornReads
