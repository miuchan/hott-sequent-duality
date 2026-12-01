import CubicalRussellUaTransport
import CubicalRelativeEquivalenceComposition
import CubicalRussellPathEquivalencePull

namespace NatCubical.Glue.Sections.FamilyMap

open BoundSides (CubeSub)

universe u v w z

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {small : Presheaf.{w}} {large : Presheaf.{z}}
variable {sourceOver : Map source small} {targetOver : Map target large} {change : Map small large}
variable (morphism : FamilyMap sourceOver targetOver change)

def identityFibreComparison :
    Data.GlueComparison (Data.identityFibreData sourceOver) (Data.identityFibreData targetOver) change where
  face _ := Iff.rfl
  base := morphism
  part := morphism
  forward _ := rfl

private theorem identityFibreBox_map {n : Nat} {base : source.At n} {extent : Extent n}
    (boundary : Data.FibreBoundary (data := Data.identityFibreData sourceOver) base extent) :
    morphism.mapBox (Data.IdentityFibre.box sourceOver boundary) =
      Data.IdentityFibre.box targetOver ((morphism.identityFibreComparison).mapFibreBoundary boundary) := by
  apply Box.ext_components
  · exact (change.natural (sourceOver.apply base) CubeSub.weaken).symm.trans
      (congrArg (fun value => large.restrict value CubeSub.weaken) (morphism.over base).symm)
  · rfl
  · rfl
  · intros
    rfl

/-- Preservation of selected composition preserves the concrete
    identity-fibre extension obtained by Kan filling. -/
theorem Preserves.identityFibreExtension {old : Kan Cofibrations.original sourceOver}
    {new : Kan Cofibrations.original targetOver} (preserves : morphism.Preserves old new) :
    morphism.identityFibreComparison.PreservesFibreExtension
      (Data.identityFibreExtension old.cchmFilling) (Data.identityFibreExtension new.cchmFilling) := by
  intro d base extent active nextActive allowed boundary
  let oldBox := Data.IdentityFibre.box sourceOver boundary
  let nextBox := Data.IdentityFibre.box targetOver ((morphism.identityFibreComparison).mapFibreBoundary boundary)
  have compares : morphism.value.apply (old.cchmFilling.fill oldBox allowed) = new.cchmFilling.fill nextBox allowed :=
    (FamilyMap.Preserves.filling morphism preserves (fun d => Extent.newest_allowed d false) oldBox allowed).trans
      (new.cchmFilling.fill_equal (morphism.identityFibreBox_map boundary) allowed allowed)
  apply Prod.ext
  · exact (morphism.value.natural (old.cchmFilling.fill oldBox allowed) (CubeSub.close true)).symm.trans
      (congrArg (fun point => target.restrict point (CubeSub.close true)) compares)
  · exact compares

end NatCubical.Glue.Sections.FamilyMap

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub)

universe u

namespace UaReindex

variable {d e : Nat} (sub : CubeSub d e)

/-- The exact output of dropping the fresh ua dimension commutes with
    arbitrary signed substitution in the exterior variables. -/
theorem drop_square :
    (cubeMap sub.lift).thenMap (uaExterior d) = (uaExterior e).thenMap (cubeMap sub) :=
  (cubeMap_compose CubeSub.weaken sub.lift).symm.trans
    ((congrArg cubeMap (weaken_lift sub)).trans (cubeMap_compose sub CubeSub.weaken))

theorem face_reflects {f : Nat} (site : (representable (e+1)).At f) :
    (uaExtent e).asFace.holds site ↔ (uaExtent d).asFace.holds ((cubeMap sub.lift).apply site) := by
  induction site using Quot.ind with
  | mk next =>
    change ((Extent.newest e false).holds next ∨ (Extent.newest e true).holds next) ↔
      ((Extent.newest d false).holds (sub.lift.thenDo next) ∨ (Extent.newest d true).holds (sub.lift.thenDo next))
    exact Iff.rfl

def faceMap : Map (uaContext e) (uaContext d) where
  apply site := ⟨(cubeMap sub.lift).apply site.val, (face_reflects sub site.val).mp site.property⟩
  natural site rest := Subtype.ext ((cubeMap sub.lift).natural site.val rest)

theorem faceMap_inclusion :
    (faceMap sub).thenMap (uaExtent d).includeFace = (uaExtent e).includeFace.thenMap (cubeMap sub.lift) :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem faceMap_exterior :
    (faceMap sub).thenMap (uaPartExterior d) = (uaPartExterior e).thenMap (cubeMap sub) := by
  apply Map.equal_of_apply_eq
  intro f point
  exact congrArg (fun change => change.apply point.val) (drop_square sub)

theorem faceMap_end (side : Bool) :
    (uaEndpointMap e side).thenMap (faceMap sub) = (cubeMap sub).thenMap (uaEndpointMap d side) := by
  have closure : (cubeMap (CubeSub.close side : CubeSub (e+1) e)).thenMap (cubeMap sub.lift) =
      (cubeMap sub).thenMap (cubeMap (CubeSub.close side : CubeSub (d+1) d)) :=
    (cubeMap_compose sub.lift (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (CubeSub.lift_close sub side)).trans (cubeMap_compose (CubeSub.close side) sub))
  apply Map.equal_of_apply_eq
  intro f parameter
  exact Subtype.ext (congrArg (fun change => change.apply parameter) closure)

theorem faceMap_side {f : Nat} (point : (uaContext e).At f) :
    uaSide ((faceMap sub).apply point) = uaSide point := by
  let side := uaSide point
  let here := (uaPartExterior e).apply point
  have identified := uaEndpoint_factor point
  have align : (faceMap sub).apply ((uaEndpointMap e side).apply here) =
      (uaEndpointMap d side).apply ((cubeMap sub).apply here) :=
    congrArg (fun change => change.apply here) (faceMap_end sub side)
  exact (congrArg uaSide ((congrArg (faceMap sub).apply identified).symm.trans align)).trans
    (uaSide_endpoint side ((cubeMap sub).apply here))

variable (A B : RussellCode.{u} d)

theorem base_pull :
    (uaBase B).reindex (cubeMap sub.lift) = uaBase (russellUniverse.restrict B sub) :=
  (B.reindex_compose (uaExterior d) (cubeMap sub.lift)).trans
    ((congrArg B.reindex (drop_square sub)).trans (B.reindex_compose (cubeMap sub) (uaExterior e)).symm)

private theorem part_end_pull (side : Bool) :
    ((uaPart A B).reindex (faceMap sub)).reindex (uaEndpointMap e side) =
      if side then russellUniverse.restrict B sub else russellUniverse.restrict A sub := by
  refine ((uaPart A B).reindex_compose (faceMap sub) (uaEndpointMap e side)).trans ?_
  refine (congrArg (uaPart A B).reindex (faceMap_end sub side)).trans ?_
  refine ((uaPart A B).reindex_compose (uaEndpointMap d side) (cubeMap sub)).symm.trans ?_
  refine (congrArg (fun (family : RussellCode.{u} d) => family.reindex (cubeMap sub)) (uaPart_endpoint A B side)).trans ?_
  cases side <;> rfl

private theorem name_under_endpoint {f : Nat} (family : Fibrant.{0,u} (uaContext e))
    (point : (uaContext e).At f) :
    family.classify.apply point =
      (family.reindex (uaEndpointMap e (uaSide point))).classify.apply ((uaPartExterior e).apply point) := by
  let side := uaSide point
  let endpoint := uaEndpointMap e side
  let name := (uaPartExterior e).apply point
  change family.reindex (nameMap point) = (family.reindex endpoint).reindex (nameMap name)
  exact ((family.reindex_compose endpoint (nameMap name)).trans
    (congrArg family.reindex ((nameMap_natural endpoint name).trans (congrArg nameMap (uaEndpoint_factor point))))).symm

/-- The whole patched part of ua commutes with exterior substitution,
    with the exact same selected Kan operation. -/
theorem part_pull :
    (uaPart A B).reindex (faceMap sub) = uaPart (russellUniverse.restrict A sub) (russellUniverse.restrict B sub) := by
  let old := (uaPart A B).reindex (faceMap sub)
  let next := uaPart (russellUniverse.restrict A sub) (russellUniverse.restrict B sub)
  have codes : old.classify = next.classify := by
    apply Map.equal_of_apply_eq
    intro f point
    let side := uaSide point
    let name := (uaPartExterior e).apply point
    have ends : old.reindex (uaEndpointMap e side) = next.reindex (uaEndpointMap e side) :=
      (part_end_pull sub A B side).trans
        (uaPart_endpoint (russellUniverse.restrict A sub) (russellUniverse.restrict B sub) side).symm
    exact (name_under_endpoint old point).trans
      ((congrArg (fun code : RussellCode.{u} e => code.classify.apply name) ends).trans
        (name_under_endpoint next point).symm)
  exact (decodeFibrant_classify old).symm.trans ((congrArg decodeFibrant codes).trans (decodeFibrant_classify next))

abbrev source := russellUniverse.restrict A sub
abbrev target := russellUniverse.restrict B sub

def baseMap :
    FamilyMap (uaBase (target sub B)).family.projection (uaBase B).family.projection (cubeMap sub.lift) :=
  (uaBase B).family.realizedMap (cubeMap sub.lift) (congrArg Fibrant.family (base_pull sub B))

def baseLift : (baseMap sub B).Lift :=
  (uaBase B).family.realizedLift (cubeMap sub.lift) (congrArg Fibrant.family (base_pull sub B))

def partMap :
    FamilyMap (uaPart (source sub A) (target sub B)).family.projection (uaPart A B).family.projection (faceMap sub) :=
  (uaPart A B).family.realizedMap (faceMap sub) (congrArg Fibrant.family (part_pull sub A B))

def partLift : (partMap sub A B).Lift :=
  (uaPart A B).family.realizedLift (faceMap sub) (congrArg Fibrant.family (part_pull sub A B))

private theorem second_heq {location : Type} {Fibre : location → Type u} {first next : Sigma Fibre} (same : first = next) :
    HEq first.2 next.2 := by
  subst next
  rfl

private theorem branch_member {n f : Nat} (first next : RussellCode.{u} n)
    (side : Bool) (member : (uaPart first next).family.total.At f) (selected : uaSide member.1 = side) :
    HEq (uaBranchMember first next side member selected).2 member.2 :=
  ((uaPart first next).family.realizedMap_value (uaEndpointMap n side)
    (congrArg Fibrant.family (uaPart_endpoint first next side)) (uaBranchMember first next side member selected)).symm.trans
      (second_heq (uaBranchMember_value first next side member selected))

private theorem endpointProjection_members (side : Bool) {f : Nat}
    (member : (if side then target sub B else source sub A).family.total.At f) :
    HEq ((endpointProjection A B sub side).value.apply member).2 member.2 := by
  cases side <;> rfl

/-- The actual selected member of each side is unchanged when projected
    to the original code presentation. -/
theorem branch_projects (side : Bool) {f : Nat}
    (member : (uaPart (source sub A) (target sub B)).family.total.At f)
    (selected : uaSide member.1 = side)
    (originalSelected : uaSide ((partMap sub A B).value.apply member).1 = side) :
    (endpointProjection A B sub side).value.apply (uaBranchMember (source sub A) (target sub B) side member selected) =
      uaBranchMember A B side ((partMap sub A B).value.apply member) originalSelected := by
  let left := uaBranchMember (source sub A) (target sub B) side member selected
  let old := (partMap sub A B).value.apply member
  let right := uaBranchMember A B side old originalSelected
  refine Sigma.ext ?_ ?_
  · exact ((endpointProjection A B sub side).over left).trans
      ((congrArg (cubeMap sub).apply (uaBranchMember_parameter (source sub A) (target sub B) side member selected)).trans
        ((congrArg (fun map => map.apply member.1) (faceMap_exterior sub).symm).trans
          ((congrArg (uaPartExterior d).apply ((partMap sub A B).over member).symm).trans
            (uaBranchMember_parameter A B side old originalSelected).symm)))
  · exact (endpointProjection_members sub A B side left).trans
      ((branch_member (source sub A) (target sub B) side member selected).trans
        (((uaPart A B).family.realizedMap_value (faceMap sub)
          (congrArg Fibrant.family (part_pull sub A B)) member).symm.trans
            (branch_member A B side old originalSelected).symm))

private theorem base_projects {f : Nat} (member : (uaBase (target sub B)).family.total.At f) :
    (B.family.reindexFamilyMap (uaExterior d)).value.apply ((baseMap sub B).value.apply member) =
    (B.family.reindexFamilyMap (cubeMap sub)).value.apply
      (((target sub B).family.reindexFamilyMap (uaExterior e)).value.apply member) := by
  refine Sigma.ext ?_ ?_
  · exact (congrArg (uaExterior d).apply ((baseMap sub B).over member)).trans
      (congrArg (fun map => map.apply member.1) (drop_square sub))
  · exact (uaBase B).family.realizedMap_value (cubeMap sub.lift)
      (congrArg Fibrant.family (base_pull sub B)) member

variable (equivalence : RelativeEquivalence A B)

private theorem branch_forward_projects (side : Bool) {f : Nat}
    (member : (if side then target sub B else source sub A).family.total.At f) :
    (endpointProjection A B sub true).value.apply
      ((uaBranchForward (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)).forward side).value.apply member) =
    (uaBranchForward A B equivalence.forward side).value.apply ((endpointProjection A B sub side).value.apply member) := by
  cases side
  · exact equivalence.forwardAt_projection (cubeMap sub) member
  · rfl

/-- The actual patched forward map, including the strict identity
    branch, commutes exactly with the two component projections. -/
theorem patchedForward_pull {f : Nat} (member : (uaPart (source sub A) (target sub B)).family.total.At f) :
    (baseMap sub B).value.apply
      ((uaPatchedForward (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)).forward).apply member) =
    (uaPatchedForward A B equivalence.forward).apply ((partMap sub A B).value.apply member) := by
  let left := (uaPatchedForward (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)).forward).apply member
  let old := (partMap sub A B).value.apply member
  let side := uaSide member.1
  have chosen : uaSide old.1 = side :=
    (congrArg uaSide ((partMap sub A B).over member)).trans (faceMap_side sub member.1)
  apply (B.family.reindexLift (uaExterior d)).ext
  · exact ((baseMap sub B).over left).trans
      ((congrArg (cubeMap sub.lift).apply
        (uaPatchedForward_over (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)).forward member)).trans
        ((congrArg Subtype.val ((partMap sub A B).over member)).symm.trans
          (uaPatchedForward_over A B equivalence.forward old).symm))
  · refine (base_projects sub B left).trans ?_
    refine (congrArg (endpointProjection A B sub true).value.apply
      (uaPatchedForward_value (source sub A) (target sub B) (equivalence.reindex (cubeMap sub)).forward side member rfl)).trans ?_
    refine (branch_forward_projects sub A B equivalence side (uaBranchMember (source sub A) (target sub B) side member rfl)).trans ?_
    exact (congrArg (uaBranchForward A B equivalence.forward side).value.apply (branch_projects sub A B side member rfl chosen)).trans
      (uaPatchedForward_value A B equivalence.forward side old chosen).symm

abbrev patchedInput :=
  uaGlueInput A B (uaPatchedForward A B equivalence.forward) (uaPatchedForward_over A B equivalence.forward)

def patchedComparison :
    Data.GlueComparison
      (patchedInput (source sub A) (target sub B) (equivalence.reindex (cubeMap sub))).glueData
      (patchedInput A B equivalence).glueData (cubeMap sub.lift) where
  face := face_reflects sub
  base := baseMap sub B
  part := ⟨(partMap sub A B).value, fun member => congrArg Subtype.val ((partMap sub A B).over member)⟩
  forward := patchedForward_pull sub A B equivalence


private theorem branch_embedding_pull (side : Bool) {f : Nat}
    (member : (if side then target sub B else source sub A).family.total.At f) :
    (partMap sub A B).value.apply ((uaBranchMap (source sub A) (target sub B) side).value.apply member) =
      (uaBranchMap A B side).value.apply ((endpointProjection A B sub side).value.apply member) := by
  let localMap := uaBranchMap (source sub A) (target sub B) side
  let oldMap := uaBranchMap A B side
  let projected := (endpointProjection A B sub side).value.apply member
  refine Sigma.ext ?_ ?_
  · exact ((partMap sub A B).over (localMap.value.apply member)).trans
      ((congrArg (faceMap sub).apply (localMap.over member)).trans
        ((congrArg (fun map => map.apply member.1) (faceMap_end sub side)).trans
          ((congrArg (uaEndpointMap d side).apply ((endpointProjection A B sub side).over member).symm).trans
            (oldMap.over projected).symm)))
  · exact ((uaPart A B).family.realizedMap_value (faceMap sub) (congrArg Fibrant.family (part_pull sub A B))
      (localMap.value.apply member)).trans
      (((uaPart (source sub A) (target sub B)).family.realizedMap_value (uaEndpointMap e side)
        (congrArg Fibrant.family (uaPart_endpoint (source sub A) (target sub B) side)) member).trans
        (((uaPart A B).family.realizedMap_value (uaEndpointMap d side) (congrArg Fibrant.family (uaPart_endpoint A B side))
          projected).trans (endpointProjection_members sub A B side member)).symm)

private abbrev pulledEquivalence := equivalence.reindex (cubeMap sub)

private def branchComparison (side : Bool) :
    Data.GlueComparison (uaBranchData (source sub A) (target sub B) (pulledEquivalence sub A B equivalence).forward side)
      (uaBranchData A B equivalence.forward side) (cubeMap sub) := by
  cases side
  · exact equivalence.reindexComparison (cubeMap sub)
  · exact (B.family.reindexFamilyMap (cubeMap sub)).identityFibreComparison

private theorem branchComparison_base (side : Bool) :
    (branchComparison sub A B equivalence side).base.value = (B.family.reindexFamilyMap (cubeMap sub)).value := by
  cases side <;> rfl

private theorem branchComparison_part (side : Bool) :
    (branchComparison sub A B equivalence side).part.value = (endpointProjection A B sub side).value := by
  cases side <;> rfl

private theorem branchExtension_preserves (side : Bool) :
    (branchComparison sub A B equivalence side).PreservesFibreExtension
      (UAPatch.branchExtension (pulledEquivalence sub A B equivalence).fibreExtension side)
      (UAPatch.branchExtension equivalence.fibreExtension side) := by
  cases side
  · exact equivalence.reindex_preservesExtension (cubeMap sub)
  · exact FamilyMap.Preserves.identityFibreExtension (B.family.reindexFamilyMap (cubeMap sub))
      (B.reindex_preserves (cubeMap sub))

section Chosen

variable {f : Nat} {base : (uaBase (target sub B)).family.total.At f} {extent : Extent f}
variable (active : (uaExtent e).asFace.holds base.1)
variable (after : (uaExtent d).asFace.holds ((baseMap sub B).value.apply base).1)
variable (boundary : Data.FibreBoundary (data := (patchedInput (source sub A) (target sub B)
  (pulledEquivalence sub A B equivalence)).glueData) base extent)

private theorem parameter_pull :
    (faceMap sub).apply (UAPatch.faceParameter active) = UAPatch.faceParameter after :=
  Subtype.ext ((baseMap sub B).over base).symm

private theorem selected_pull :
    uaSide (UAPatch.faceParameter after) = uaSide (UAPatch.faceParameter active) :=
  (congrArg uaSide (parameter_pull sub B active after).symm).trans (faceMap_side sub (UAPatch.faceParameter active))

private theorem projectedBoundary_pull (side : Bool) (selected : uaSide (UAPatch.faceParameter active) = side)
    (nextSelected : uaSide (UAPatch.faceParameter after) = side) :
    HEq ((branchComparison sub A B equivalence side).mapFibreBoundary
      (UAPatch.projectBoundary boundary active side selected))
      (UAPatch.projectBoundary ((patchedComparison sub A B equivalence).mapFibreBoundary boundary) after side nextSelected) := by
  apply Data.FibreBoundary.heq_fields
  · rw [branchComparison_base]
    exact (base_projects sub B base).symm
  · rfl
  · intro g further before visible
    change (branchComparison sub A B equivalence side).part.value.apply
      (UAPatch.projectPiece boundary active side selected further before) =
      UAPatch.projectPiece ((patchedComparison sub A B equivalence).mapFibreBoundary boundary) after side nextSelected further visible
    rw [branchComparison_part]
    exact branch_projects sub A B side (boundary.piece.value further before) _ _
  · intro g further before visible
    change (branchComparison sub A B equivalence side).base.value.apply
      (((target sub B).family.reindexFamilyMap (uaExterior e)).value.apply (boundary.path.value further before)) =
      (B.family.reindexFamilyMap (uaExterior d)).value.apply ((baseMap sub B).value.apply (boundary.path.value further visible))
    rw [branchComparison_base]
    exact (base_projects sub B (boundary.path.value further visible)).symm

set_option maxHeartbeats 2000000 in
/-- The selected ua fibre operation commutes with arbitrary exterior
    name change. This compares the original supplied left operation and
    the selected identity-filling right operation separately. -/
theorem patchedExtension_pull :
    (patchedComparison sub A B equivalence).PreservesFibreExtension
      (uaPatchedExtension (source sub A) (target sub B) (pulledEquivalence sub A B equivalence).forward
        (pulledEquivalence sub A B equivalence).fibreExtension)
      (uaPatchedExtension A B equivalence.forward equivalence.fibreExtension) := by
  intro f base extent active after allowed boundary
  let restricted := pulledEquivalence sub A B equivalence
  let liftedBoundary := (patchedComparison sub A B equivalence).mapFibreBoundary boundary
  let side := uaSide (UAPatch.faceParameter active)
  let there := selected_pull sub B active after
  let localChoice := UAPatch.chosenPoint boundary active side rfl restricted.fibreExtension allowed
  let original := UAPatch.chosenPoint liftedBoundary after side there equivalence.fibreExtension allowed
  let branch := branchComparison sub A B equivalence side
  let mapped := ((branchExtension_preserves sub A B equivalence side)
    (UAPatch.projectBase.apply base) extent True.intro True.intro allowed (UAPatch.projectBoundary boundary active side rfl))
  have names : branch.base.value.apply (UAPatch.projectBase.apply base) =
      UAPatch.projectBase.apply ((baseMap sub B).value.apply base) := by
    change (branchComparison sub A B equivalence side).base.value.apply _ = _
    rw [branchComparison_base]
    exact (base_projects sub B base).symm
  have boundaries := projectedBoundary_pull sub A B equivalence active after boundary side rfl there
  let extension := UAPatch.branchExtension equivalence.fibreExtension side
  have pieces : (endpointProjection A B sub side).value.apply localChoice.piece = original.piece := by
    have selection := (congrArg Prod.fst mapped).trans
      (extension.piece_congr names rfl boundaries True.intro True.intro allowed allowed)
    rw [branchComparison_part] at selection
    exact selection
  have paths : (B.family.reindexFamilyMap (cubeMap sub)).value.apply localChoice.path = original.path := by
    have selection := (congrArg Prod.snd mapped).trans
      (extension.path_congr names rfl boundaries True.intro True.intro allowed allowed)
    rw [branchComparison_base] at selection
    exact selection
  have oldChoice := UAPatch.extendOn_choice liftedBoundary after equivalence.fibreExtension allowed there rfl
  refine Eq.trans ?_ (congrArg (fun point => (point.piece, point.path)) oldChoice)
  apply Prod.ext
  · exact (branch_embedding_pull sub A B side localChoice.piece).trans
      (congrArg (uaBranchMap A B side).value.apply pieces)
  · apply (B.family.reindexLift (uaExterior d)).ext
    · exact ((baseMap sub B).over (UAPatch.liftPath side localChoice)).trans
        (((cubeMap sub.lift).natural base.1 CubeSub.weaken).symm.trans
          (congrArg (fun point => (representable (d+1)).restrict point CubeSub.weaken) ((baseMap sub B).over base).symm))
    · exact (base_projects sub B (UAPatch.liftPath side localChoice)).trans
        ((congrArg (B.family.reindexFamilyMap (cubeMap sub)).value.apply (UAPatch.liftPath_value side localChoice)).trans
          (paths.trans (UAPatch.liftPath_value side original).symm))

end Chosen


private def liftPartSite {f : Nat} (site : (representable (e+1)).At f) (member : (uaPart A B).family.total.At f)
    (named : member.1.val = (cubeMap sub.lift).apply site) : (uaContext e).At f :=
  ⟨site, (face_reflects sub site).mpr (named ▸ member.1.property)⟩

private theorem liftPartNamed {f : Nat} (site : (representable (e+1)).At f) (member : (uaPart A B).family.total.At f)
    (named : member.1.val = (cubeMap sub.lift).apply site) :
    member.1 = (faceMap sub).apply (liftPartSite sub A B site member named) :=
  Subtype.ext named

def patchedPartLift : (patchedComparison sub A B equivalence).part.Lift where
  lift site member named := (partLift sub A B).lift (liftPartSite sub A B site member named) member
    (liftPartNamed sub A B site member named)
  lift_parameter site member named := congrArg Subtype.val ((partLift sub A B).lift_parameter
    (liftPartSite sub A B site member named) member (liftPartNamed sub A B site member named))
  lift_value site member named := (partLift sub A B).lift_value (liftPartSite sub A B site member named) member
    (liftPartNamed sub A B site member named)
  ext whereEqual valueEqual := (partLift sub A B).ext (Subtype.ext whereEqual) valueEqual

def patchedLift : (patchedComparison sub A B equivalence).familyMap.Lift :=
  (patchedComparison sub A B equivalence).familyLift (baseLift sub B) (patchedPartLift sub A B equivalence)

theorem patchedPart_preserves :
    (patchedComparison sub A B equivalence).partAlongFace.Preserves
      (uaPart (source sub A) (target sub B)).kan (uaPart A B).kan :=
  (uaPart A B).realized_preserves (faceMap sub) (part_pull sub A B).symm

abbrev patchedRawKan :=
  (patchedInput A B equivalence).glueData.cchmGlueKan (uaBase B).kan (uaPart A B).kan
    (patchedInput A B equivalence).test (patchedInput A B equivalence).presented
    (uaPatchedExtension A B equivalence.forward equivalence.fibreExtension)

/-- The arbitrary exterior name substitution preserves the complete
    selected raw Kan operation for the two-face ua construction. -/
theorem patchedRawKan_pull :
    (patchedComparison sub A B equivalence).familyMap.Preserves
      (patchedRawKan (source sub A) (target sub B) (pulledEquivalence sub A B equivalence))
      (patchedRawKan A B equivalence) :=
  let original := patchedInput A B equivalence
  let pulled := patchedInput (source sub A) (target sub B) (pulledEquivalence sub A B equivalence)
  (patchedComparison sub A B equivalence).cchmGlueKan_preserves
    pulled.base.kan original.base.kan pulled.part.kan original.part.kan
    ((uaBase B).realized_preserves (cubeMap sub.lift) (base_pull sub B).symm)
    (patchedPart_preserves sub A B equivalence)
    pulled.test original.test pulled.presented original.presented
    (uaPatchedExtension (source sub A) (target sub B) (pulledEquivalence sub A B equivalence).forward
      (pulledEquivalence sub A B equivalence).fibreExtension)
    (uaPatchedExtension A B equivalence.forward equivalence.fibreExtension)
    (patchedExtension_pull sub A B equivalence)


end UaReindex

end NatCubical.Glue.Sections.Russell
