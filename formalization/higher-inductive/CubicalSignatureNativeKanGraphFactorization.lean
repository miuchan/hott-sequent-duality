import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureMixedFramePullbacks
import CubicalPresheafSigmaKan
import CubicalSignatureNativeSmallKanDisplay
import CubicalSignatureNativeRelativeKanGraphComparison
import CubicalPresheafBasedPathKan
import CubicalKanPreservationDescent

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphFactorization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit)
open SignatureNativeKanLeftLifting (Lifts completion)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant)
open BrownMappingPathFibration (pullbackKan relativeEnds RelativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (ContractedFibres UniformFillers)
open DependentSum (composedKan projectsFirst projectsFirst_preserves secondBox firstBox)
open SignatureNativeRelativeKanSmallness (Small SmallAt completed_small)
open SignatureNativeSmallKanDisplay (model encode decode iso encode_decode decode_encode decode_preserves map_preserves namedUniform)

universe u

noncomputable section

section Contraction

variable {S T : Context.{u}} {project : Map T S}
  (insert : Map S T) (split : insert.thenMap project = Map.identityMap S)

private abbrev ends (side : Bool) : Map T T := if side then Map.identityMap T else project.thenMap insert

include split in
private theorem endsOver (side : Bool) : (ends (project := project) insert side).thenMap project = project := by
  cases side
  · exact congrArg project.thenMap split
  · rfl

private abbrev request := pathRequest project (constantLine project) (ends (project := project) insert) (endsOver insert split)

private theorem requestAtSeed :
    (insert.thenMap (constant T)).thenMap (relativeEndsMap project) = insert.thenMap (request insert split) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext project
  · exact (project.natural (insert.apply point) CubeSub.weaken).symm
  · funext side
    cases side
    · exact (restrict_weaken_close T (insert.apply point) false).trans
        (congrArg (fun map => insert.apply (map.apply point)) split).symm
    · exact restrict_weaken_close T (insert.apply point) true

/-- Left lifting of the given section contracts every strict fibre of
    the relative Kan projection, while retaining both whole endpoints. -/
def contract (lifting : Lifts insert) (kan : Kan Cofibrations.original project) :
    ContractedFibres project := by
  let result := lifting (relativeEndsMap project) (relativeEndsKan project kan)
    (insert.thenMap (constant T)) (request insert split) (requestAtSeed insert split)
  let path := Classical.choose result
  let reads := (Classical.choose_spec result).2
  exact {
    centre := insert
    sectionAt := fun point => congrArg (fun map => map.apply point) split
    line := path.apply
    overLine := fun point => congrArg (fun map => (map.apply point).named) reads
    lower := fun point => congrArg (fun map => (map.apply point).point false) reads
    upper := fun point => congrArg (fun map => (map.apply point).point true) reads
    natural := path.natural }

end Contraction

section Factor

variable {S T A B : Context.{u}} {sourceOver : Map S A} {targetOver : Map T B} {base : Map A B}
  (move : FamilyMap sourceOver targetOver base)
  (sourceKan : Kan Cofibrations.original sourceOver) (targetKan : Kan Cofibrations.original targetOver)

abbrev Pair := targetOver.pullback (sourceOver.thenMap base)
private abbrev first := targetOver.pullbackProjection (sourceOver.thenMap base)
private abbrev second := targetOver.pullbackFamilyMap (sourceOver.thenMap base)
private abbrev pairOver := (first (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).thenMap sourceOver
private abbrev firstKan := pullbackKan targetOver (sourceOver.thenMap base) targetKan
private abbrev pairKan := composedKan sourceKan (firstKan (sourceOver := sourceOver) (base := base) targetKan)

def graph : Map S (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) where
  apply point := ⟨(point, move.value.apply point), move.over point⟩
  natural point sub := Subtype.ext (Prod.ext rfl (move.value.natural point sub))

private abbrev seed : Object (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) :=
  ⟨S, graph move⟩

abbrev Total := (free (seed move)).carrier.total
private abbrev pairProjection := (free (seed move)).carrier.project

/-- Choose the composition of the graph-relative completion over the
    product of the source and the reindexed target. -/
def factorKan : Kan Cofibrations.original ((pairProjection move).thenMap pairOver) :=
  composedKan (pairKan sourceKan targetKan) (chosenKan (seed move))

abbrev insertSeed : Map S (Total move) := (seedUnit (seed move)).val

private def pairRight : FamilyMap (pairOver (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) targetOver base where
  value := targetOver.pullbackForget (sourceOver.thenMap base)
  over point := point.property

private theorem rightBox {d : Nat} (box : Box pairOver d) (allowed : Cofibrations.original.allows box.extent) :
    (second (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox (secondBox sourceKan box allowed) =
      (pairRight (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox box :=
  Box.ext_components
    (congrArg base.apply (sourceKan.cchmFilling.atParameter (firstBox box) allowed)) rfl rfl
    (fun _ _ _ => rfl)

private theorem pairRight_preserves :
    (pairRight (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).Preserves
      (pairKan sourceKan targetKan) targetKan :=
  fun box allowed => targetKan.compose_equal (rightBox (targetOver := targetOver) (base := base) sourceKan box allowed) _ _

def left : FamilyMap ((pairProjection move).thenMap pairOver) sourceOver (Map.identityMap A) :=
  (projectsFirst pairOver (pairProjection move)).thenFamily (projectsFirst sourceOver first)

def right : FamilyMap ((pairProjection move).thenMap pairOver) targetOver base :=
  (projectsFirst pairOver (pairProjection move)).thenFamily pairRight

theorem left_preserves : (left move).Preserves (factorKan move sourceKan targetKan) sourceKan :=
  FamilyMap.Preserves.thenFamily
    (projectsFirst_preserves (pairKan sourceKan targetKan) (chosenKan (seed move)))
    (projectsFirst_preserves sourceKan (firstKan (sourceOver := sourceOver) (base := base) targetKan))

theorem right_preserves : (right move).Preserves (factorKan move sourceKan targetKan) targetKan :=
  FamilyMap.Preserves.thenFamily
    (projectsFirst_preserves (pairKan sourceKan targetKan) (chosenKan (seed move)))
    (pairRight_preserves (base := base) sourceKan targetKan)

theorem left_reads : (insertSeed move).thenMap (left move).value = Map.identityMap S :=
  congrArg (fun map => map.thenMap first) (seedUnit (seed move)).property

theorem right_reads : (insertSeed move).thenMap (right move).value = move.value :=
  congrArg (fun map => map.thenMap (targetOver.pullbackForget (sourceOver.thenMap base))) (seedUnit (seed move)).property

/-- The left leg is uniformly marked by the actual graph section and the
    completion's lifting property. Its construction never requires the
    original strict forward arrow to preserve chosen composition. -/
def left_uniform : UniformFillers (over := (left move).value) Cofibrations.original :=
  let relative := composedKan (firstKan (sourceOver := sourceOver) (base := base) targetKan) (chosenKan (seed move))
  (contract (insertSeed move) (left_reads move) (completion (seed move)) relative).toUniformFillers relative

section KnownBox

open SignatureNativeRelativeKanGraphComparison (relativeBox)

abbrev seedFamily := SignatureNativeRelativeKanOffSeed.graphFamily (seed move) pairOver

variable {d : Nat} (box : Box sourceOver d) (allowed : Cofibrations.original.allows box.extent)

private def oldFilling : FillingImage box :=
  ⟨sourceKan.cchmFilling.fill box allowed, sourceKan.cchmFilling.atParameter box allowed,
    sourceKan.cchmFilling.lower box allowed, sourceKan.cchmFilling.onSide box allowed⟩

private abbrev firstRead :=
  projectsFirst sourceOver (first (sourceOver := sourceOver) (targetOver := targetOver) (base := base))

private abbrev middleBox := DependentSum.firstBox ((seedFamily move).mapBox box)

private theorem seed_point {e : Nat} (point : S.At e) :
    (pairProjection move).apply ((insertSeed move).apply point) = (graph move).apply point :=
  congrArg (fun map => map.apply point) (seedUnit (seed move)).property

private theorem first_box : (firstRead (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox
    (middleBox move box) = box :=
  Box.ext_components rfl rfl (congrArg first.apply (seed_point move box.cap))
    (fun sub before _ => congrArg first.apply (seed_point move (box.side.value sub before)))

private theorem next_box : (pairRight (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox
    (middleBox move box) = move.mapBox box :=
  Box.ext_components rfl rfl (congrArg pairRight.value.apply (seed_point move box.cap))
    (fun sub before _ => congrArg pairRight.value.apply (seed_point move (box.side.value sub before)))

/-- A copied request with an inactive exterior guard still receives a
    new free cell in the graph completion. -/
theorem copied_box_off_seed (inactive : ¬ box.extent.holds CubeSub.identity) (old : S.At d) :
    (factorKan move sourceKan targetKan).compose ((seedFamily move).mapBox box) allowed ≠ (insertSeed move).apply old :=
  SignatureNativeRelativeKanOffSeed.graph_box_off_seed (seed move) pairOver
    (pairKan sourceKan targetKan) box allowed inactive old

variable (known : move.value.apply (sourceKan.cchmFilling.fill box allowed) =
  targetKan.cchmFilling.fill (move.mapBox box) allowed)

include known in
private theorem pair_fill_known (paired : Box (pairOver (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) d)
    (admitted : Cofibrations.original.allows paired.extent)
    (firstRead_box : (firstRead (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox paired = box)
    (rightRead_box : (pairRight (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox paired =
      move.mapBox box) :
    (graph move).apply (sourceKan.cchmFilling.fill box allowed) =
      (pairKan sourceKan targetKan).cchmFilling.fill paired admitted := by
  apply Subtype.ext
  apply Prod.ext
  · exact ((FamilyMap.Preserves.filling firstRead
      (projectsFirst_preserves sourceKan (firstKan (sourceOver := sourceOver) (base := base) targetKan))
      (fun _ => ⟨.literal 0 false, rfl⟩) paired admitted).trans
      (sourceKan.cchmFilling.fill_equal firstRead_box admitted allowed)).symm
  · exact known.trans (((FamilyMap.Preserves.filling pairRight
      (pairRight_preserves (base := base) sourceKan targetKan) (fun _ => ⟨.literal 0 false, rfl⟩)
      paired admitted).trans (targetKan.cchmFilling.fill_equal rightRead_box admitted allowed)).symm)

include known in
/-- Exact preservation of the chosen whole filler at this one box
    identifies the composed relative base line with the original graph. -/
theorem known_parameter :
    (graph move).apply (sourceKan.cchmFilling.fill box allowed) =
      (relativeBox (seed move) pairOver (pairKan sourceKan targetKan) box allowed).parameter :=
  pair_fill_known move sourceKan targetKan box allowed known (middleBox move box) allowed
    (first_box move box) (next_box move box)

/-- Compare the completed composition with the old graph value on a
    single known box. The comparison lies over the entire fixed pair
    of input and output names. -/
def known_path : (Total move).At (d + 1) :=
  SignatureNativeRelativeKanGraphComparison.path (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known)

theorem known_path_lower :
    (Total move).restrict (known_path move sourceKan targetKan box allowed known) (CubeSub.close false) =
      (factorKan move sourceKan targetKan).compose ((seedFamily move).mapBox box) allowed :=
  SignatureNativeRelativeKanGraphComparison.path_lower (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known)

theorem known_path_upper :
    (Total move).restrict (known_path move sourceKan targetKan box allowed known) (CubeSub.close true) =
      (insertSeed move).apply (sourceKan.compose box allowed) :=
  (SignatureNativeRelativeKanGraphComparison.path_upper (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known)).trans
    (congrArg (insertSeed move).apply (sourceKan.cchmFilling.upper box allowed))

theorem known_path_over :
    (pairProjection move).apply (known_path move sourceKan targetKan box allowed known) =
      (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).restrict
        ((graph move).apply (sourceKan.compose box allowed)) CubeSub.weaken :=
  (SignatureNativeRelativeKanGraphComparison.path_over (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known)).trans
    (congrArg (fun value => (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).restrict
      ((graph move).apply value) CubeSub.weaken) (sourceKan.cchmFilling.upper box allowed))

theorem known_path_side (probe : CubeSub d e) (active : box.extent.holds probe) :
    (Total move).restrict (known_path move sourceKan targetKan box allowed known) probe.lift =
      (((seedFamily move).mapBox box).side.endpoint true).constantWall.value probe active :=
  SignatureNativeRelativeKanGraphComparison.path_side (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known) probe active

include known in
theorem known_pull {e : Nat} (sub : CubeSub d e) :
    move.value.apply (sourceKan.cchmFilling.fill (box.pull sub) (Cofibrations.original.pull allowed sub)) =
      targetKan.cchmFilling.fill (move.mapBox (box.pull sub)) (Cofibrations.original.pull allowed sub) :=
  (congrArg move.value.apply (sourceKan.cchmFilling.natural box allowed sub).symm).trans
    ((move.value.natural _ sub.lift).symm.trans
      ((congrArg (fun value => T.restrict value sub.lift) known).trans
        ((targetKan.cchmFilling.natural (move.mapBox box) allowed sub).trans
          (targetKan.cchmFilling.fill_equal (move.mapBox_pull box sub) _ _))))

theorem known_path_pull {e : Nat} (sub : CubeSub d e) :
    (Total move).restrict (known_path move sourceKan targetKan box allowed known) sub.lift =
      known_path move sourceKan targetKan (box.pull sub) (Cofibrations.original.pull allowed sub)
        (known_pull move sourceKan targetKan box allowed known sub) :=
  (SignatureNativeRelativeKanGraphComparison.path_pull (seed move) pairOver (pairKan sourceKan targetKan)
    allowed (oldFilling sourceKan box allowed) (known_parameter move sourceKan targetKan box allowed known) sub).trans
    (SignatureNativeRelativeKanGraphComparison.path_equal (seed move) pairOver (pairKan sourceKan targetKan)
      (Cofibrations.original.pull allowed sub) ((oldFilling sourceKan box allowed).pull sub) _ rfl _
      (oldFilling sourceKan (box.pull sub) (Cofibrations.original.pull allowed sub))
      (sourceKan.cchmFilling.natural box allowed sub) _)

theorem known_path_equal {nextBox : Box sourceOver d} (same : box = nextBox)
    (nextAllowed : Cofibrations.original.allows nextBox.extent)
    (nextKnown : move.value.apply (sourceKan.cchmFilling.fill nextBox nextAllowed) =
      targetKan.cchmFilling.fill (move.mapBox nextBox) nextAllowed) :
    known_path move sourceKan targetKan box allowed known =
      known_path move sourceKan targetKan nextBox nextAllowed nextKnown := by
  cases same
  rfl

end KnownBox

section Anchor

private abbrev restriction := (pairProjection move).pullback (graph move)
private abbrev restrictionBase := (pairProjection move).pullbackProjection (graph move)
private abbrev restrictionInto := (pairProjection move).pullbackFamilyMap (graph move)
private abbrev restrictionKan := pullbackKan (pairProjection move) (graph move) (chosenKan (seed move))

private def restrictionSeed : Map S (restriction move) where
  apply point := ⟨(point, (insertSeed move).apply point), seed_point move point⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((insertSeed move).natural point sub))

private theorem restriction_split : (restrictionSeed move).thenMap (restrictionBase move) = Map.identityMap S := rfl

/-- The anchored cover stores a path over a *constant graph value* from
    the inserted seed to its free endpoint. -/
abbrev Anchor := BasedPathKan.Total (restrictionBase move) (restrictionSeed move) (restriction_split move)

private abbrev anchorProjection :=
  BasedPathKan.projection (restrictionBase move) (restrictionSeed move) (restriction_split move)

private abbrev anchorRelativeKan :=
  BasedPathKan.kan (restrictionBase move) (restrictionSeed move) (restriction_split move) (restrictionKan move)

private abbrev anchorEndpoint :=
  BasedPathKan.freeEndpoint (restrictionBase move) (restrictionSeed move) (restriction_split move)

private abbrev anchorRelative :=
  (anchorEndpoint move).thenFamily (restrictionInto move)

def anchorKan : Kan Cofibrations.original ((anchorProjection move).thenMap sourceOver) :=
  composedKan sourceKan (anchorRelativeKan move)

def anchorLeft : FamilyMap ((anchorProjection move).thenMap sourceOver) sourceOver (Map.identityMap A) :=
  projectsFirst sourceOver (anchorProjection move)

theorem anchorLeft_preserves : (anchorLeft move).Preserves (anchorKan move sourceKan) sourceKan :=
  projectsFirst_preserves sourceKan (anchorRelativeKan move)

def anchorLeft_uniform : UniformFillers (over := (anchorLeft move).value) Cofibrations.original :=
  BasedPathKan.uniform (restrictionBase move) (restrictionSeed move) (restriction_split move) (restrictionKan move)

/-- Read the free endpoint of the anchored path over the original
    source arity. Its entire pair image is the original graph. -/
def anchorInto : FamilyMap ((anchorProjection move).thenMap sourceOver) ((pairProjection move).thenMap pairOver)
    (Map.identityMap A) where
  value := (anchorRelative move).value
  over point := congrArg pairOver.apply ((anchorRelative move).over point)

theorem anchorInto_left : (anchorInto move).value.thenMap (left move).value = (anchorLeft move).value :=
  Map.equal_of_apply_eq fun point => congrArg first.apply ((anchorRelative move).over point)

theorem anchorInto_right : (anchorInto move).value.thenMap (right move).value = (anchorLeft move).value.thenMap move.value :=
  Map.equal_of_apply_eq fun point => congrArg pairRight.value.apply ((anchorRelative move).over point)

private theorem relative_preserves :
    (anchorRelative move).Preserves (anchorRelativeKan move) (chosenKan (seed move)) :=
  FamilyMap.Preserves.thenFamily
    (BasedPathKan.free_preserves (restrictionBase move) (restrictionSeed move) (restriction_split move) (restrictionKan move))
    (fun _ _ => rfl)

variable {d : Nat} (box : Box ((anchorProjection move).thenMap sourceOver) d)
  (allowed : Cofibrations.original.allows box.extent)

abbrev ancestorBox := (anchorLeft move).mapBox box
private abbrev pairBox := DependentSum.firstBox ((anchorInto move).mapBox box)

private theorem anchor_left_box :
    (firstRead (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox (pairBox move box) =
      ancestorBox move box :=
  Box.ext_components rfl rfl (congrArg first.apply ((anchorRelative move).over box.cap))
    (fun sub active _ => congrArg first.apply ((anchorRelative move).over (box.side.value sub active)))

private theorem anchor_right_box :
    (pairRight (sourceOver := sourceOver) (targetOver := targetOver) (base := base)).mapBox (pairBox move box) =
      move.mapBox (ancestorBox move box) :=
  Box.ext_components rfl rfl (congrArg pairRight.value.apply ((anchorRelative move).over box.cap))
    (fun sub active _ => congrArg pairRight.value.apply ((anchorRelative move).over (box.side.value sub active)))

variable (known : move.value.apply (sourceKan.cchmFilling.fill (ancestorBox move box) allowed) =
  targetKan.cchmFilling.fill (move.mapBox (ancestorBox move box)) allowed)

include known in
private theorem inner_boxes :
    (anchorRelative move).mapBox (DependentSum.secondBox sourceKan box allowed) =
      DependentSum.secondBox (pairKan sourceKan targetKan) ((anchorInto move).mapBox box) allowed :=
  Box.ext_components
    (pair_fill_known move sourceKan targetKan (ancestorBox move box) allowed known (pairBox move box) allowed
      (anchor_left_box move box) (anchor_right_box move box))
    rfl rfl (fun _ _ _ => rfl)

include known in
/-- A source request with the known full-filler comparison has the
    exact same inner relative request on the two chosen completions.
    Thus the free endpoint preserves this particular computation. -/
theorem anchorInto_compose :
    (anchorInto move).value.apply ((anchorKan move sourceKan).compose box allowed) =
      (factorKan move sourceKan targetKan).compose ((anchorInto move).mapBox box) allowed :=
  (relative_preserves move (DependentSum.secondBox sourceKan box allowed) allowed).trans
    ((chosenKan (seed move)).compose_equal (inner_boxes move sourceKan targetKan box allowed known) _ _)

end Anchor

section Small

variable (smallSource : Small.{u} S) (smallTarget : Small.{u} T)

include smallSource smallTarget in
private theorem smallPair : Small.{u} (Pair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((smallSource d).product (smallTarget d))

include smallSource smallTarget in
theorem smallTotal : Small.{u} (Total move) :=
  completed_small (seed move) (smallPair (sourceOver := sourceOver) (targetOver := targetOver) (base := base)
    smallSource smallTarget) smallSource

private abbrev finalOver := (pairProjection move).thenMap pairOver

/-- The graph-relative completion has an actual small displayed
    presentation over the source arity. -/
def nativeModel : Fibrant.{u+1,u} A :=
  model (finalOver move) (smallTotal move smallSource smallTarget) (factorKan move sourceKan targetKan)

private abbrev decodeFactor := decode (finalOver move) (smallTotal move smallSource smallTarget)

def nativeLeft : FamilyMap (nativeModel move sourceKan targetKan smallSource smallTarget).family.projection sourceOver (Map.identityMap A) :=
  (decodeFactor move smallSource smallTarget).thenFamily (left move)

def nativeRight : FamilyMap (nativeModel move sourceKan targetKan smallSource smallTarget).family.projection targetOver base :=
  (decodeFactor move smallSource smallTarget).thenFamily (right move)

def nativeSeed : Map S (nativeModel move sourceKan targetKan smallSource smallTarget).family.total :=
  (insertSeed move).thenMap (encode (finalOver move) (smallTotal move smallSource smallTarget)).value

private theorem seed_decodes :
    (nativeSeed move sourceKan targetKan smallSource smallTarget).thenMap (decodeFactor move smallSource smallTarget).value =
      insertSeed move :=
  congrArg (insertSeed move).thenMap (encode_decode (finalOver move) (smallTotal move smallSource smallTarget))

theorem nativeLeft_reads :
    (nativeSeed move sourceKan targetKan smallSource smallTarget).thenMap
      (nativeLeft move sourceKan targetKan smallSource smallTarget).value = Map.identityMap S :=
  (congrArg (fun map => map.thenMap (left move).value) (seed_decodes move sourceKan targetKan smallSource smallTarget)).trans
    (left_reads move)

theorem nativeRight_reads :
    (nativeSeed move sourceKan targetKan smallSource smallTarget).thenMap
      (nativeRight move sourceKan targetKan smallSource smallTarget).value = move.value :=
  (congrArg (fun map => map.thenMap (right move).value) (seed_decodes move sourceKan targetKan smallSource smallTarget)).trans
    (right_reads move)

theorem nativeLeft_preserves :
    (nativeLeft move sourceKan targetKan smallSource smallTarget).Preserves
      (nativeModel move sourceKan targetKan smallSource smallTarget).kan sourceKan :=
  map_preserves (finalOver move) (smallTotal move smallSource smallTarget) (factorKan move sourceKan targetKan)
    (left move) sourceKan (left_preserves move sourceKan targetKan)

theorem nativeRight_preserves :
    (nativeRight move sourceKan targetKan smallSource smallTarget).Preserves
      (nativeModel move sourceKan targetKan smallSource smallTarget).kan targetKan :=
  map_preserves (finalOver move) (smallTotal move smallSource smallTarget) (factorKan move sourceKan targetKan)
    (right move) targetKan (right_preserves move sourceKan targetKan)

def nativeLeft_uniform :
    UniformFillers (over := (nativeLeft move sourceKan targetKan smallSource smallTarget).value) Cofibrations.original :=
  namedUniform (finalOver move) (smallTotal move smallSource smallTarget) (left move).value (left_uniform move targetKan)

include smallSource smallTarget in
private theorem smallRestriction : Small.{u} (restriction move) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((smallSource d).product (smallTotal move smallSource smallTarget d))

include smallSource smallTarget in
theorem smallAnchor : Small.{u} (Anchor move) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((smallSource d).product (smallRestriction move smallSource smallTarget (d+1)))

private abbrev anchorOver := (anchorProjection move).thenMap sourceOver

/-- Small displayed reification of the uniformly marked anchor. -/
def nativeAnchor : Fibrant.{u+1,u} A :=
  model (anchorOver move) (smallAnchor move smallSource smallTarget) (anchorKan move sourceKan)

private abbrev anchorDecode := decode (anchorOver move) (smallAnchor move smallSource smallTarget)
private abbrev factorEncode := encode (finalOver move) (smallTotal move smallSource smallTarget)

def nativeAnchorLeft :
    FamilyMap (nativeAnchor move sourceKan smallSource smallTarget).family.projection sourceOver (Map.identityMap A) :=
  (anchorDecode move smallSource smallTarget).thenFamily (anchorLeft move)

def nativeAnchorSeed : Map S (nativeAnchor move sourceKan smallSource smallTarget).family.total :=
  (BasedPathKan.stationary (restrictionBase move) (restrictionSeed move) (restriction_split move)).thenMap
    (encode (anchorOver move) (smallAnchor move smallSource smallTarget)).value

theorem nativeAnchorLeft_reads :
    (nativeAnchorSeed move sourceKan smallSource smallTarget).thenMap
      (nativeAnchorLeft move sourceKan smallSource smallTarget).value = Map.identityMap S :=
  congrArg (fun change => ((BasedPathKan.stationary (restrictionBase move)
    (restrictionSeed move) (restriction_split move)).thenMap change).thenMap (anchorLeft move).value)
    (encode_decode (anchorOver move) (smallAnchor move smallSource smallTarget))

def nativeAnchorInto :
    FamilyMap (nativeAnchor move sourceKan smallSource smallTarget).family.projection
      (nativeModel move sourceKan targetKan smallSource smallTarget).family.projection (Map.identityMap A) :=
  (anchorDecode move smallSource smallTarget).thenFamily
    ((anchorInto move).thenFamily (factorEncode move smallSource smallTarget))

theorem nativeAnchorLeft_preserves : (nativeAnchorLeft move sourceKan smallSource smallTarget).Preserves
    (nativeAnchor move sourceKan smallSource smallTarget).kan sourceKan :=
  map_preserves (anchorOver move) (smallAnchor move smallSource smallTarget) (anchorKan move sourceKan)
    (anchorLeft move) sourceKan (anchorLeft_preserves move sourceKan)

def nativeAnchorLeft_uniform :
    UniformFillers (over := (nativeAnchorLeft move sourceKan smallSource smallTarget).value) Cofibrations.original :=
  namedUniform (anchorOver move) (smallAnchor move smallSource smallTarget) (anchorLeft move).value (anchorLeft_uniform move)

theorem nativeAnchorInto_left :
    (nativeAnchorInto move sourceKan targetKan smallSource smallTarget).value.thenMap
      (nativeLeft move sourceKan targetKan smallSource smallTarget).value =
    (nativeAnchorLeft move sourceKan smallSource smallTarget).value :=
  (congrArg (fun change => (((anchorDecode move smallSource smallTarget).value.thenMap (anchorInto move).value).thenMap
      change).thenMap (left move).value) (encode_decode (finalOver move) (smallTotal move smallSource smallTarget))).trans
    (congrArg (anchorDecode move smallSource smallTarget).value.thenMap (anchorInto_left move))

theorem nativeAnchorInto_right :
    (nativeAnchorInto move sourceKan targetKan smallSource smallTarget).value.thenMap
      (nativeRight move sourceKan targetKan smallSource smallTarget).value =
    (nativeAnchorLeft move sourceKan smallSource smallTarget).value.thenMap move.value :=
  (congrArg (fun change => (((anchorDecode move smallSource smallTarget).value.thenMap (anchorInto move).value).thenMap
      change).thenMap (right move).value) (encode_decode (finalOver move) (smallTotal move smallSource smallTarget))).trans
    (congrArg (anchorDecode move smallSource smallTarget).value.thenMap (anchorInto_right move))

private theorem encode_preserves {E C : Context.{u}} (over : Map E C) (small : Small.{u} E)
    (chosen : Kan Cofibrations.original over) : (encode over small).Preserves chosen (model over small chosen).kan := by
  have comp : (decode over small).thenFamily (encode over small) =
      FamilyMap.identityFamily (model over small chosen).family.projection :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (decode_encode over small)
  have particular : ((decode over small).thenFamily (encode over small)).Preserves
      (model over small chosen).kan (model over small chosen).kan :=
    comp.symm ▸ FamilyMap.identity_preserves (model over small chosen).kan
  intro d box allowed
  exact FamilyMap.Preserves.cancel_surjective_left
    (first := decode over small) (next := encode over small)
    (fun _ point => ⟨(encode over small).value.apply point, (iso over small).forward_backward point⟩)
    (decode_preserves over small chosen) particular (d := d) box allowed

variable {d : Nat} (box : Box (nativeAnchor move sourceKan smallSource smallTarget).family.projection d)
  (allowed : Cofibrations.original.allows box.extent)

private abbrev decodedBox := (anchorDecode move smallSource smallTarget).mapBox box

private theorem mappedAncestor :
    ancestorBox move (decodedBox move sourceKan smallSource smallTarget box) =
      (nativeAnchorLeft move sourceKan smallSource smallTarget).mapBox box :=
  FamilyMap.mapBox_then (anchorDecode move smallSource smallTarget) (anchorLeft move) box

variable (known : move.value.apply (sourceKan.cchmFilling.fill
    ((nativeAnchorLeft move sourceKan smallSource smallTarget).mapBox box) allowed) =
  targetKan.cchmFilling.fill (move.mapBox ((nativeAnchorLeft move sourceKan smallSource smallTarget).mapBox box)) allowed)

include known in
private theorem knownDecoded :
    move.value.apply (sourceKan.cchmFilling.fill (ancestorBox move (decodedBox move sourceKan smallSource smallTarget box)) allowed) =
    targetKan.cchmFilling.fill (move.mapBox (ancestorBox move (decodedBox move sourceKan smallSource smallTarget box))) allowed := by
  have exactKnown : ∀ (ancestor : Box sourceOver d),
      ancestor = (nativeAnchorLeft move sourceKan smallSource smallTarget).mapBox box →
      ∀ allowedAncestor : Cofibrations.original.allows ancestor.extent,
        move.value.apply (sourceKan.cchmFilling.fill ancestor allowedAncestor) =
        targetKan.cchmFilling.fill (move.mapBox ancestor) allowedAncestor := by
    intro ancestor same allowedAncestor
    subst ancestor
    exact known
  exact exactKnown _ (mappedAncestor move sourceKan smallSource smallTarget box) allowed

include known in
/-- The exact box read survives reification of both the anchored cover
    and the free graph completion. -/
theorem nativeAnchorInto_compose :
    (nativeAnchorInto move sourceKan targetKan smallSource smallTarget).value.apply
      ((nativeAnchor move sourceKan smallSource smallTarget).kan.compose box allowed) =
    (nativeModel move sourceKan targetKan smallSource smallTarget).kan.compose
      ((nativeAnchorInto move sourceKan targetKan smallSource smallTarget).mapBox box) allowed := by
  let decode := anchorDecode move smallSource smallTarget
  let encode := factorEncode move smallSource smallTarget
  let actual := decodedBox move sourceKan smallSource smallTarget box
  have onDecode := decode_preserves (anchorOver move) (smallAnchor move smallSource smallTarget)
    (anchorKan move sourceKan) box allowed
  have onInner := anchorInto_compose move sourceKan targetKan actual allowed
    (knownDecoded move sourceKan targetKan smallSource smallTarget box allowed known)
  have onEncode := encode_preserves (finalOver move) (smallTotal move smallSource smallTarget)
    (factorKan move sourceKan targetKan) ((anchorInto move).mapBox actual) allowed
  have sameBox := (FamilyMap.mapBox_then (anchorInto move) encode actual).trans
    (FamilyMap.mapBox_then decode ((anchorInto move).thenFamily encode) box)
  exact (congrArg (fun point => encode.value.apply ((anchorInto move).value.apply point)) onDecode).trans
    ((congrArg encode.value.apply onInner).trans
      (onEncode.trans ((nativeModel move sourceKan targetKan smallSource smallTarget).kan.compose_equal sameBox _ _)))

end Small

end Factor
end
end NatCubical.Glue.Sections.SignatureNativeKanGraphFactorization
