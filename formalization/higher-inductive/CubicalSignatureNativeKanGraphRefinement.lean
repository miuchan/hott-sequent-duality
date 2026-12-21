import CubicalPresheafBasedPathAction
import CubicalSignatureNativeKanGraphFactorization
import CubicalSignatureNativeRelativeKanForward

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphRefinement

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativeRelativeKanForward (forward forward_seed forward_congr forward_id forward_comp)
open SignatureNativeKanGraphFactorization (Pair graph Total insertSeed Anchor anchorLeft anchorInto left right)

universe u

noncomputable section

variable {S R T A B D : Context.{u}} {first : Map S A} {next : Map R D} {target : Map T B}
  {oldBase : Map A B} {newBase : Map D B} {change : Map A D}
  (oldGraph : FamilyMap first target oldBase) (newGraph : FamilyMap next target newBase)
  (move : FamilyMap first next change)
  (baseSquare : change.thenMap newBase = oldBase)
  (triangle : move.value.thenMap newGraph.value = oldGraph.value)

private abbrev oldPair := Pair (sourceOver := first) (targetOver := target) (base := oldBase)
private abbrev newPair := Pair (sourceOver := next) (targetOver := target) (base := newBase)

/-- A strict refinement over the fixed target acts on both literal
    pair coordinates of the original graph completion. -/
def pairMap (move : FamilyMap first next change) (baseSquare : change.thenMap newBase = oldBase) :
    Map (oldPair (first := first) (target := target) (oldBase := oldBase))
      (newPair (next := next) (target := target) (newBase := newBase)) where
  apply value := ⟨(move.value.apply value.val.1, value.val.2), value.property.trans
    ((congrArg (fun name => name.apply (first.apply value.val.1)) baseSquare).symm.trans
      ((congrArg newBase.apply (move.over value.val.1)).symm))⟩
  natural value sub := Subtype.ext (Prod.ext (move.value.natural value.val.1 sub) rfl)

private abbrev seed (f : FamilyMap first target oldBase) : Object (oldPair (first := first) (target := target) (oldBase := oldBase)) :=
  ⟨S, graph f⟩

private def seedMap : FamilyMap (graph oldGraph) (graph newGraph) (pairMap (target := target) move baseSquare) where
  value := move.value
  over point := Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point) triangle))

/-- The chosen relative whole fillers of the graph completion give
    a canonical strict map for every original refinement square. -/
def totalMap : FamilyMap (free (seed oldGraph)).carrier.project (free (seed newGraph)).carrier.project
    (pairMap (target := target) move baseSquare) :=
  forward (X := seed oldGraph) (Y := seed newGraph) (seedMap oldGraph newGraph move baseSquare triangle)

theorem total_seed : (insertSeed oldGraph).thenMap (totalMap oldGraph newGraph move baseSquare triangle).value =
    move.value.thenMap (insertSeed newGraph) :=
  forward_seed (X := seed oldGraph) (Y := seed newGraph) (seedMap oldGraph newGraph move baseSquare triangle)

theorem total_left : (totalMap oldGraph newGraph move baseSquare triangle).value.thenMap (left newGraph).value =
    (left oldGraph).value.thenMap move.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun read => read.val.1) ((totalMap oldGraph newGraph move baseSquare triangle).over point)

theorem total_right : (totalMap oldGraph newGraph move baseSquare triangle).value.thenMap (right newGraph).value =
    (right oldGraph).value :=
  Map.equal_of_apply_eq fun point => congrArg (fun read => read.val.2) ((totalMap oldGraph newGraph move baseSquare triangle).over point)

private abbrev restriction (f : FamilyMap first target oldBase) := (free (seed f)).carrier.project.pullback (graph f)
private abbrev projection (f : FamilyMap first target oldBase) := (free (seed f)).carrier.project.pullbackProjection (graph f)
private abbrev read (f : FamilyMap first target oldBase) := (free (seed f)).carrier.project.pullbackForget (graph f)

private def restrictionSeed (f : FamilyMap first target oldBase) : Map S (restriction f) where
  apply point := ⟨(point, (insertSeed f).apply point), congrArg (fun map => map.apply point) (seedUnit (seed f)).property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((insertSeed f).natural point sub))

private def restrictionMap : FamilyMap (projection oldGraph) (projection newGraph) move.value where
  value := ⟨fun point => ⟨(move.value.apply point.val.1, (totalMap oldGraph newGraph move baseSquare triangle).value.apply point.val.2),
    ((totalMap oldGraph newGraph move baseSquare triangle).over point.val.2).trans
      ((congrArg (pairMap (target := target) move baseSquare).apply point.property).trans
        ((seedMap oldGraph newGraph move baseSquare triangle).over point.val.1).symm)⟩,
    fun point sub => Subtype.ext (Prod.ext (move.value.natural point.val.1 sub)
      ((totalMap oldGraph newGraph move baseSquare triangle).value.natural point.val.2 sub))⟩
  over _ := rfl

private theorem restriction_seed : (restrictionSeed oldGraph).thenMap (restrictionMap oldGraph newGraph move baseSquare triangle).value =
    move.value.thenMap (restrictionSeed newGraph) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point) (total_seed oldGraph newGraph move baseSquare triangle)))

/-- The same arbitrary refinement carries the exact original based
    anchors and their complete paths. -/
def anchorMap : Map (Anchor oldGraph) (Anchor newGraph) :=
  BasedPathKan.map (sourceSplit := rfl) (targetSplit := rfl) (restrictionMap oldGraph newGraph move baseSquare triangle)
    (restriction_seed oldGraph newGraph move baseSquare triangle)

theorem anchor_left : (anchorMap oldGraph newGraph move baseSquare triangle).thenMap (anchorLeft newGraph).value =
    (anchorLeft oldGraph).value.thenMap move.value := rfl

theorem anchor_into : (anchorMap oldGraph newGraph move baseSquare triangle).thenMap (anchorInto newGraph).value =
    (anchorInto oldGraph).value.thenMap (totalMap oldGraph newGraph move baseSquare triangle).value :=
  congrArg (fun map => map.thenMap (read newGraph))
    (BasedPathKan.map_endpoint (sourceSplit := rfl) (targetSplit := rfl)
      (restrictionMap oldGraph newGraph move baseSquare triangle) (restriction_seed oldGraph newGraph move baseSquare triangle))

abbrev anchorSeed (f : FamilyMap first target oldBase) : Map S (Anchor f) :=
  BasedPathKan.stationary (projection f) (restrictionSeed f) rfl

theorem anchor_seed : (anchorSeed oldGraph).thenMap (anchorMap oldGraph newGraph move baseSquare triangle) =
    move.value.thenMap (anchorSeed newGraph) :=
  BasedPathKan.map_stationary (sourceSplit := rfl) (targetSplit := rfl)
    (restrictionMap oldGraph newGraph move baseSquare triangle) (restriction_seed oldGraph newGraph move baseSquare triangle)

private theorem forward_chain {A B C : Context.{u}} {X : Object A} {Y : Object B} {Z : Object C}
    {p : Map A B} {q : Map B C} {r : Map A C} (baseReads : r = p.thenMap q)
    (first : FamilyMap X.project Y.project p) (next : FamilyMap Y.project Z.project q)
    (whole : FamilyMap X.project Z.project r) (same : whole.value = first.value.thenMap next.value) :
    (forward first).value.thenMap (forward next).value = (forward whole).value :=
  (congrArg (fun (map : FamilyMap (free X).carrier.project (free Z).carrier.project (p.thenMap q)) => map.value)
    (forward_comp first next)).symm.trans
      (forward_congr (X := X) (Y := Z) baseReads whole (first.thenFamily next) same).symm

section Laws

/-- The actual chosen graph refinement of an identity is the identity. -/
theorem total_id :
    (totalMap oldGraph oldGraph (FamilyMap.identityFamily first) rfl rfl).value = Map.identityMap _ := by
  have baseRead : pairMap (target := target) (oldBase := oldBase) (newBase := oldBase)
      (FamilyMap.identityFamily first) rfl = Map.identityMap _ :=
    Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  exact (forward_congr (X := seed oldGraph) (Y := seed oldGraph) baseRead
    (seedMap oldGraph oldGraph (FamilyMap.identityFamily first) rfl rfl)
    (FamilyMap.identityFamily (graph oldGraph)) rfl).trans
      (congrArg FamilyMap.value (forward_id (seed oldGraph)))

theorem anchor_id : anchorMap oldGraph oldGraph (FamilyMap.identityFamily first) rfl rfl = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl
    (congrArg (fun value => value.apply point.val.2.val.2) (total_id oldGraph)))))

variable {U Q : Context.{u}} {last : Map U Q} {lastBase : Map Q B} {onward : Map D Q}
    (finalGraph : FamilyMap last target lastBase) (later : FamilyMap next last onward)
    (lastBaseSquare : onward.thenMap lastBase = newBase)
    (lastTriangle : later.value.thenMap finalGraph.value = newGraph.value)

abbrev compositeBase := (congrArg change.thenMap lastBaseSquare).trans baseSquare
abbrev compositeTriangle := (congrArg move.value.thenMap lastTriangle).trans triangle

set_option maxHeartbeats 900000 in
/-- Composition is strict on the raw chosen graph completions. It
    compares the entire free action, not just its two projections. -/
theorem total_comp :
    (totalMap oldGraph newGraph move baseSquare triangle).value.thenMap
      (totalMap newGraph finalGraph later lastBaseSquare lastTriangle).value =
    (totalMap oldGraph finalGraph (move.thenFamily later)
      (compositeBase baseSquare lastBaseSquare) (compositeTriangle (move := move) (triangle := triangle) (later := later) (lastTriangle := lastTriangle))).value := by
  let firstSeed := seedMap oldGraph newGraph move baseSquare triangle
  let nextSeed := seedMap newGraph finalGraph later lastBaseSquare lastTriangle
  let wholeSeed := seedMap oldGraph finalGraph (move.thenFamily later)
    (compositeBase baseSquare lastBaseSquare) (compositeTriangle (move := move) (triangle := triangle) (later := later) (lastTriangle := lastTriangle))
  have baseRead : pairMap (target := target) (move.thenFamily later) (compositeBase baseSquare lastBaseSquare) =
      (pairMap (target := target) move baseSquare).thenMap (pairMap (target := target) later lastBaseSquare) :=
    Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  exact @forward_chain (oldPair (first := first) (target := target) (oldBase := oldBase))
    (newPair (next := next) (target := target) (newBase := newBase))
    (oldPair (first := last) (target := target) (oldBase := lastBase))
    (seed oldGraph) (seed newGraph) (seed finalGraph)
    (pairMap (target := target) move baseSquare) (pairMap (target := target) later lastBaseSquare)
    (pairMap (target := target) (move.thenFamily later) (compositeBase baseSquare lastBaseSquare))
    baseRead firstSeed nextSeed wholeSeed rfl

/-- The original based anchors obey the same strict composition law,
    including the entire path and not just its free endpoint. -/
theorem anchor_comp :
    (anchorMap oldGraph newGraph move baseSquare triangle).thenMap
      (anchorMap newGraph finalGraph later lastBaseSquare lastTriangle) =
    anchorMap oldGraph finalGraph (move.thenFamily later)
      (compositeBase baseSquare lastBaseSquare) (compositeTriangle (move := move) (triangle := triangle) (later := later) (lastTriangle := lastTriangle)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl
    (congrArg (fun value => value.apply point.val.2.val.2)
      (total_comp oldGraph newGraph move baseSquare triangle finalGraph later lastBaseSquare lastTriangle)))))

end Laws

end
end NatCubical.Glue.Sections.SignatureNativeKanGraphRefinement
