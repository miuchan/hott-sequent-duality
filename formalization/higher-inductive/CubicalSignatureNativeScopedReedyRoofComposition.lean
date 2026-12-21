import CubicalSignatureNativeScopedReedyRoofDiagram
import CubicalSignatureNativeReedyScopedComposition
import CubicalSignatureNativeScopedReedyStationaryVertex

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofComposition

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeReedyReplacement (freeRelative)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeScopedReedyRoofRendering (operation operation_interior atNode)
open SignatureNativeReedyScopedRoofOperations (parameterKan chosen_reads)
open SignatureNativeScopedReedyRoofDiagram (rawMove castBox castBox_extent augmented_first_box roof map map_decode preserves_at)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeRelativeRoofRenderingMaps (rawFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BoundSides (CubeSub)

universe u

noncomputable section

section Transport

variable {E F A B : Context.{u}} {before before' : Map E A} {after after' : Map F B} {base : Map A B}
  {first : FamilyMap before after base} {next : FamilyMap before' after' base}
  (source : before = before') (target : after = after') (value : first.value = next.value)
  {d : Nat} (box : Box before d)

include value in
private theorem map_cast :
    next.mapBox (castBox source box) = castBox target (first.mapBox box) := by
  cases source
  cases target
  have same : first = next := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  cases same
  rfl

include target value in
private theorem compare_compose
    {left : Kan Cofibrations.original before} {left' : Kan Cofibrations.original before'}
    {right : Kan Cofibrations.original after} {right' : Kan Cofibrations.original after'}
    (leftReads : HEq left left') (rightReads : HEq right right') (ok : Cofibrations.original.allows box.extent) :
    let allowed : Cofibrations.original.allows (castBox source box).extent := (castBox_extent source box).symm ▸ ok
    (first.value.apply (left.compose box ok) = right.compose (first.mapBox box) ok) ↔
      (next.value.apply (left'.compose (castBox source box) allowed) =
        right'.compose (next.mapBox (castBox source box)) allowed) := by
  cases source
  cases target
  cases eq_of_heq leftReads
  cases eq_of_heq rightReads
  have same : first = next := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  cases same
  rfl

end Transport

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (thin : ∀ {j k : shape.Node}, Subsingleton (shape.Edge j k))
  (bound : ∀ i, shape.rank i < cut+extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))
  {i j : shape.Node} (edge : shape.Edge i j)

local notation "Raw" => complete arity cell shape cut extra
local notation "Kind" => SignatureNativeReedyRoofAugmentedProfile.kind arity cell shape assoc cut extra bound coverage
local notation "Augment" => SignatureNativeReedyRoofAugmentedProfile.augment arity cell shape assoc cut extra bound coverage
local notation "ParameterKan" => fun k => parameterKan arity cell shape assoc cut extra bound k (Kind k)
local notation "ParameterMove" => SignatureNativeReedyRoofAugmentedProfile.moveFamily arity cell shape assoc cut extra bound coverage
local notation "Chosen" => operation arity cell shape assoc cut extra (@thin) bound coverage
local notation "Physical" => rawFamily arity cell (shape.arrow edge) (rawMove arity cell shape cut extra bound edge)

private abbrev reads (k : shape.Node) := chosen_reads arity cell shape assoc cut extra bound k (Kind k)

private abbrev scopedMove :=
  SignatureNativeReedyScopedComposition.mapFamily Raw assoc bound cut edge (Kind i) (Kind j)
    (SignatureNativeReedyRoofAugmentedProfile.move_input arity cell shape assoc cut extra bound coverage edge)

abbrev ParameterFillingAgrees {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i) d)
    (ok : Cofibrations.original.allows box.extent) : Prop :=
  (ParameterMove edge).value.apply ((ParameterKan i).cchmFilling.fill ((Augment i).mapBox box) ok) =
    (ParameterKan j).cchmFilling.fill ((Augment j).mapBox ((Physical).mapBox box)) ok

theorem projects (k : shape.Node) : (Augment k).Preserves (Chosen k) (ParameterKan k) := by
  let read := (reads arity cell shape assoc cut extra bound coverage k).symm
  let selected := SignatureNativeScopedReedyStationaryVertex.chosenAt arity cell shape assoc cut extra
    (@thin) bound coverage k (Kind k)
  let first := DependentSum.projectsFirst
    (SignatureNativeReedyScopedRoofOperations.parameter arity cell shape assoc cut extra bound k (Kind k))
    (SignatureNativeReedyAugmentedProfile.augment Raw assoc bound cut k (Kind k))
  have exactKan : HEq (Chosen k) selected :=
    (SignatureNativeRelativeReedyStationaryCharts.retagKan_heq arity cell
      (SignatureNativeReedyAugmentedProfile.augment_forget Raw assoc bound cut k (Kind k)).symm (Chosen k)).symm
  intro d box ok
  apply (compare_compose (first := Augment k) (next := first)
    (right := ParameterKan k) (right' := ParameterKan k) read rfl rfl box exactKan HEq.rfl ok).mpr
  exact SignatureNativeScopedReedyStationaryVertex.keeps arity cell shape assoc cut extra (@thin) bound coverage k
    (castBox read box) ((castBox_extent read box).symm ▸ ok)

/-- The actual interior refinement preserves composition at an original
    physical box once the associated whole augmented fillers agree. -/
theorem compose_at {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i) d)
    (ok : Cofibrations.original.allows box.extent)
    (source : cut ≤ shape.rank i) (target : cut ≤ shape.rank j)
    (keeps : ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge box ok) :
    (Physical).value.apply ((Chosen i).compose box ok) =
      (Chosen j).compose ((Physical).mapBox box) ok := by
  let sourceRead := (reads arity cell shape assoc cut extra bound coverage i).symm
  let targetRead := (reads arity cell shape assoc cut extra bound coverage j).symm
  let check := castBox sourceRead box
  let checkOK : Cofibrations.original.allows check.extent := (castBox_extent sourceRead box).symm ▸ ok
  let mapped := scopedMove arity cell shape assoc cut extra bound coverage edge
  have firstRead := augmented_first_box arity cell shape assoc cut extra bound coverage i box
  have mappedRead := map_cast (first := Physical) (next := mapped) sourceRead targetRead rfl box
  have nextRead := (congrArg DependentSum.firstBox mappedRead).trans
    (augmented_first_box arity cell shape assoc cut extra bound coverage j ((Physical).mapBox box))
  have fills : (ParameterMove edge).value.apply
      ((ParameterKan i).cchmFilling.fill (DependentSum.firstBox check) checkOK) =
        (ParameterKan j).cchmFilling.fill (DependentSum.firstBox (mapped.mapBox check)) checkOK :=
    (congrArg (ParameterMove edge).value.apply ((ParameterKan i).cchmFilling.fill_equal firstRead checkOK ok)).trans
      (keeps.trans ((ParameterKan j).cchmFilling.fill_equal nextRead checkOK ok).symm)
  apply (compare_compose (first := Physical) (next := mapped) sourceRead targetRead rfl box
    (operation_interior arity cell shape assoc cut extra (@thin) bound coverage i source)
    (operation_interior arity cell shape assoc cut extra (@thin) bound coverage j target) ok).mpr
  exact SignatureNativeReedyScopedComposition.compose_at Raw assoc bound cut (@thin) edge (Kind i) (Kind j)
    (SignatureNativeReedyRoofAugmentedProfile.move_input arity cell shape assoc cut extra bound coverage edge)
    source target (fun k later => SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative
      (start arity cell shape cut) extra k (bound k) later)
    extra (bound i) (ParameterKan i) (ParameterKan j) check checkOK fills

private theorem injective_of_identity {E Q : Context.{u}} {move : Map E Q} (size : Q = E)
    (reads : HEq move (Map.identityMap E)) (d : Nat) : Function.Injective (@move.apply d) := by
  cases size
  cases eq_of_heq reads
  exact fun _ _ same => same

/-- At a retained target the augmentation is its whole carrier. Equality
    of the designated parameter lines implies the original composition
    equation at that target. -/
theorem compose_at_kept {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i) d)
    (ok : Cofibrations.original.allows box.extent) (hit : shape.rank j < cut)
    (keeps : ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge box ok) :
    (Physical).value.apply ((Chosen i).compose box ok) =
      (Chosen j).compose ((Physical).mapBox box) ok := by
  let move := (ParameterMove edge).value
  let sourceBox := (Augment i).mapBox box
  let targetBox := (Augment j).mapBox ((Physical).mapBox box)
  let sourceFill := (ParameterKan i).cchmFilling.fill sourceBox ok
  let targetKan := ParameterKan j
  let sourceKan := ParameterKan i
  let output := (Chosen i).compose box ok
  have first := projects arity cell shape assoc cut extra (@thin) bound coverage i box ok
  have next := projects arity cell shape assoc cut extra (@thin) bound coverage j ((Physical).mapBox box) ok
  have compatible := congrArg (fun map => map.apply output)
    (SignatureNativeReedyRoofAugmentedProfile.augment_move arity cell shape assoc cut extra bound coverage edge)
  apply injective_of_identity
    (SignatureNativeReedyRoofAugmentedProfile.kept_space arity cell shape assoc cut extra bound coverage j hit)
    (SignatureNativeReedyRoofAugmentedProfile.kept_map arity cell shape assoc cut extra bound coverage j hit)
  exact compatible.symm.trans ((congrArg move.apply first).trans
    ((congrArg move.apply (sourceKan.cchmFilling.upper sourceBox ok)).symm.trans
      ((move.natural sourceFill (CubeSub.close true)).symm.trans
        ((congrArg (fun cube => (SignatureNativeReedyRoofAugmentedProfile.Q arity cell shape assoc cut extra
          bound coverage j).restrict cube (CubeSub.close true)) keeps).trans
          ((targetKan.cchmFilling.upper targetBox ok).trans next.symm)))))

variable (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ k, SmallAt.{u} (Σ l, shape.Edge k l))

local notation "Roof" => roof arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "Render" => atNode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots
local notation "MoveRoof" => map arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots

/-- Agreement of the projected filled line gives the composition law on
    the actual named roof arrow. This applies to both interior and
    retained targets. -/
theorem rendered_compose_at {d : Nat} (box : Box (Roof i).apex.project d)
    (ok : Cofibrations.original.allows box.extent)
    (keeps : ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge
      ((Render i).chart.decode.mapBox box) ok) :
    (MoveRoof edge).value.value.apply ((Roof i).apex.family.kan.compose box ok) =
      (Roof j).apex.family.kan.compose ((MoveRoof edge).value.display.value.mapBox box) ok := by
  apply preserves_at arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots edge box ok
  by_cases hit : shape.rank j < cut
  · exact compose_at_kept arity cell shape assoc cut extra (@thin) bound coverage edge
      ((Render i).chart.decode.mapBox box) ok hit keeps
  · have inside := Nat.le_of_not_gt hit
    exact compose_at arity cell shape assoc cut extra (@thin) bound coverage edge
      ((Render i).chart.decode.mapBox box) ok (Nat.le_trans inside (Nat.le_of_lt (shape.descends edge))) inside keeps

/-- An exact response on the rendered roof gives the corresponding
    parameter response. This direction applies in particular to strict
    arrows between original retained selected roofs. -/
theorem parameter_agrees_of_rendered_filling {d : Nat} (box : Box (Roof i).apex.project d)
    (ok : Cofibrations.original.allows box.extent)
    (keeps : (MoveRoof edge).value.value.apply ((Roof i).apex.family.kan.cchmFilling.fill box ok) =
      (Roof j).apex.family.kan.cchmFilling.fill ((MoveRoof edge).value.display.value.mapBox box) ok) :
    ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge
      ((Render i).chart.decode.mapBox box) ok := by
  let readSource := (Render i).chart.decode
  let into := (Render j).chart.decode
  let displayed := (MoveRoof edge).value.display.value
  let physical := Physical
  let move := ParameterMove edge
  let first := Augment i
  let next := Augment j
  let zero := fun n => Extent.newest_allowed n false
  have total := map_decode arity cell shape assoc cut extra (@thin) bound coverage smallArity smallSlots edge
  have square : displayed.thenFamily into = readSource.thenFamily physical :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) total
  have request : into.mapBox (displayed.mapBox box) = physical.mapBox (readSource.mapBox box) :=
    (FamilyMap.mapBox_then displayed into box).trans
      ((congrArg (fun map => map.mapBox box) square).trans (FamilyMap.mapBox_then readSource physical box).symm)
  have raw := SignatureNativeReedyRoofAugmentedProfile.augment_move arity cell shape assoc cut extra bound coverage edge
  have parameters : (readSource.value.thenMap first.value).thenMap move.value =
      (displayed.value.thenMap into.value).thenMap next.value :=
    (congrArg readSource.value.thenMap raw).trans (congrArg (fun map => map.thenMap next.value) total.symm)
  have firstFill := FamilyMap.Preserves.filling readSource (Render i).chart.decode_preserves zero box ok
  have source := FamilyMap.Preserves.filling first
    (projects arity cell shape assoc cut extra (@thin) bound coverage i) zero (readSource.mapBox box) ok
  have lastFill := FamilyMap.Preserves.filling into (Render j).chart.decode_preserves zero (displayed.mapBox box) ok
  have target := FamilyMap.Preserves.filling next
    (projects arity cell shape assoc cut extra (@thin) bound coverage j) zero (into.mapBox (displayed.mapBox box)) ok
  exact (congrArg move.value.apply ((congrArg first.value.apply firstFill).trans source)).symm.trans
    ((congrArg (fun read => read.apply ((Roof i).apex.family.kan.cchmFilling.fill box ok)) parameters).trans
      ((congrArg (fun result => next.value.apply (into.value.apply result)) keeps).trans
        ((congrArg next.value.apply lastFill).trans (target.trans
          ((ParameterKan j).cchmFilling.fill_equal (congrArg next.mapBox request) ok ok)))))

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyRoofComposition
