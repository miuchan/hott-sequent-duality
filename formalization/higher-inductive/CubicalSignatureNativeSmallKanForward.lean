import CubicalSignatureNativeRelativeKanForward
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeSmallKanForward

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeChart nativeChart_over nativeReading
  nativeReading_preserves nativeSeedUnit nativeSeedUnit_reads realization)

universe u

noncomputable section

variable {A B C : Context.{u}} {X : Object A} {Y : Object B} {Z : Object C}
  {f : Map A B} {g : Map B C}

private theorem chart_back_over (base : Small.{u} A) (total : Small.{u} X.total) :
    (nativeChart X base total).backward.thenMap (nativeModel X base total).family.projection =
      (free X).carrier.project := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := nativeChart X base total
  exact (congrArg (fun name => name.apply (chart.backward.apply point)) (nativeChart_over X base total)).symm.trans
    (congrArg (free X).carrier.project.apply (chart.forward_backward point))

private theorem chart_injective (base : Small.{u} A) (total : Small.{u} X.total) {d : Nat} :
    Function.Injective (@(nativeChart X base total).forward.apply d) :=
  fun first next same => ((nativeChart X base total).backward_forward first).symm.trans
    ((congrArg (nativeChart X base total).backward.apply same).trans ((nativeChart X base total).backward_forward next))

variable (sourceBase : Small.{u} A) (sourceTotal : Small.{u} X.total)
  (targetBase : Small.{u} B) (targetTotal : Small.{u} Y.total)
  (map : FamilyMap X.project Y.project f)

private abbrev source := nativeChart X sourceBase sourceTotal
private abbrev target := nativeChart Y targetBase targetTotal
private abbrev whole := SignatureNativeRelativeKanForward.forward map

/-- The exact forward map on the two native small completions. Each
    object's smallness is needed only at the actual source or target. -/
def forward : FamilyMap (nativeModel X sourceBase sourceTotal).family.projection
    (nativeModel Y targetBase targetTotal).family.projection f where
  value := ((source sourceBase sourceTotal).forward.thenMap (whole map).value).thenMap
    (target targetBase targetTotal).backward
  over point :=
    (congrArg (fun name => name.apply ((whole map).value.apply ((source sourceBase sourceTotal).forward.apply point)))
      (chart_back_over targetBase targetTotal)).trans
      (((whole map).over ((source sourceBase sourceTotal).forward.apply point)).trans
        (congrArg f.apply (congrArg (fun name => name.apply point) (nativeChart_over X sourceBase sourceTotal))))

theorem forward_reads :
    (forward sourceBase sourceTotal targetBase targetTotal map).value.thenMap (target targetBase targetTotal).forward =
      (source sourceBase sourceTotal).forward.thenMap (whole map).value :=
  Map.equal_of_apply_eq fun point => (target targetBase targetTotal).forward_backward
    ((whole map).value.apply ((source sourceBase sourceTotal).forward.apply point))

theorem forward_seed :
    (nativeSeedUnit X sourceBase sourceTotal).thenMap (forward sourceBase sourceTotal targetBase targetTotal map).value =
      map.value.thenMap (nativeSeedUnit Y targetBase targetTotal) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply chart_injective targetBase targetTotal
  let original := SignatureNativeRelativeKanForward.forward_seed map
  have oldAt := congrArg (fun name => name.apply point) (nativeSeedUnit_reads X sourceBase sourceTotal)
  have newAt := congrArg (fun name => name.apply (map.value.apply point)) (nativeSeedUnit_reads Y targetBase targetTotal)
  exact (congrArg (fun name => name.apply ((nativeSeedUnit X sourceBase sourceTotal).apply point))
    (forward_reads sourceBase sourceTotal targetBase targetTotal map)).trans
      ((congrArg (whole map).value.apply oldAt).trans ((congrArg (fun name => name.apply point) original).trans newAt.symm))

theorem forward_id :
    forward sourceBase sourceTotal sourceBase sourceTotal (FamilyMap.identityFamily X.project) =
      FamilyMap.identityFamily (nativeModel X sourceBase sourceTotal).family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply chart_injective sourceBase sourceTotal
  exact (congrArg (fun name => name.apply point)
    (forward_reads sourceBase sourceTotal sourceBase sourceTotal (FamilyMap.identityFamily X.project))).trans
      (congrArg (fun name => name.value.apply ((source sourceBase sourceTotal).forward.apply point))
        (SignatureNativeRelativeKanForward.forward_id X))

theorem forward_comp (laterBase : Small.{u} C) (laterTotal : Small.{u} Z.total)
    (next : FamilyMap Y.project Z.project g) :
    forward sourceBase sourceTotal laterBase laterTotal (map.thenFamily next) =
      (forward sourceBase sourceTotal targetBase targetTotal map).thenFamily
        (forward targetBase targetTotal laterBase laterTotal next) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply chart_injective laterBase laterTotal
  have first := congrArg (fun name => name.apply point) (forward_reads sourceBase sourceTotal targetBase targetTotal map)
  have nextAt := congrArg (fun name => name.apply ((forward sourceBase sourceTotal targetBase targetTotal map).value.apply point))
    (forward_reads targetBase targetTotal laterBase laterTotal next)
  exact (congrArg (fun name => name.apply point)
    (forward_reads sourceBase sourceTotal laterBase laterTotal (map.thenFamily next))).trans
      ((congrArg (fun name => name.value.apply ((source sourceBase sourceTotal).forward.apply point))
        (SignatureNativeRelativeKanForward.forward_comp map next)).trans
          ((congrArg (whole next).value.apply first).symm.trans nextAt.symm))

theorem forward_congr {base : Map A B} (sameBase : f = base)
    (next : FamilyMap X.project Y.project base)
    (sameValue : map.value = next.value) :
    (forward sourceBase sourceTotal targetBase targetTotal map).value =
      (forward sourceBase sourceTotal targetBase targetTotal next).value := by
  cases sameBase
  cases FamilyMap.equal_of_value_eq (fun point => congrArg (fun name => name.apply point) sameValue)
  rfl


private def chartFamily (base : Small.{u} A) (total : Small.{u} X.total) :
    FamilyMap (nativeModel X base total).family.projection (free X).carrier.project (Map.identityMap _) :=
  ⟨(nativeChart X base total).forward, fun point =>
    congrArg (fun name => name.apply point) (nativeChart_over X base total)⟩

private theorem chart_keeps (base : Small.{u} A) (total : Small.{u} X.total) :
    (chartFamily base total).Preserves (nativeModel X base total).kan (chosenKan X) := by
  intro d box allowed
  let prior := nativeReading X base total
  have boxes : prior.mapBox box = (chartFamily base total).mapBox box :=
    Box.ext_components ((realization base).backward_forward box.parameter) rfl rfl (fun _ _ _ => rfl)
  exact (nativeReading_preserves X base total box allowed).trans
    ((chosenKan X).compose_equal boxes allowed allowed)

/-- The native small forward map retains the actual chosen Kan
    compositions of the two relative completions. -/
theorem forward_kan :
    (forward sourceBase sourceTotal targetBase targetTotal map).Preserves
      (nativeModel X sourceBase sourceTotal).kan (nativeModel Y targetBase targetTotal).kan := by
  intro d box allowed
  let first := chartFamily sourceBase sourceTotal
  let last := chartFamily targetBase targetTotal
  let whole := SignatureNativeRelativeKanForward.forward map
  let move := forward sourceBase sourceTotal targetBase targetTotal map
  let firstKan := (nativeModel X sourceBase sourceTotal).kan
  let nextKan := (nativeModel Y targetBase targetTotal).kan
  have square : move.value.thenMap last.value = first.value.thenMap whole.value :=
    forward_reads sourceBase sourceTotal targetBase targetTotal map
  have boxes : whole.mapBox (first.mapBox box) = last.mapBox (move.mapBox box) := by
    apply Box.ext_components (left := whole.mapBox (first.mapBox box))
      (right := last.mapBox (move.mapBox box)) rfl rfl
    · exact congrArg (fun map => map.apply box.cap) square.symm
    · intro e sub shown _
      exact congrArg (fun map => map.apply (box.side.value sub shown)) square.symm
  apply chart_injective targetBase targetTotal
  change last.value.apply (move.value.apply (firstKan.compose box allowed)) =
    last.value.apply (nextKan.compose (move.mapBox box) allowed)
  exact (congrArg (fun name => name.apply (firstKan.compose box allowed)) square).trans
    ((congrArg whole.value.apply (chart_keeps sourceBase sourceTotal box allowed)).trans
      ((SignatureNativeRelativeKanForward.forward_kan map (first.mapBox box) allowed).trans
        (((chosenKan Y).compose_equal boxes allowed allowed).trans
          (chart_keeps targetBase targetTotal (move.mapBox box) allowed).symm)))

end
end NatCubical.Glue.Sections.SignatureNativeSmallKanForward
