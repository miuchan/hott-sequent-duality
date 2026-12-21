import CubicalSignatureNativeKanGraphRefinement

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphRefinement

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallKanDisplay (displayed decode encode encode_decode decode_encode)
open SignatureNativeKanGraphFactorization (nativeModel nativeLeft nativeRight nativeAnchor nativeAnchorLeft nativeAnchorInto
  nativeAnchorSeed smallTotal smallAnchor left right anchorLeft anchorInto Total Anchor)

universe u

noncomputable section

section Charts

variable {E F G A B C : Context.{u}} (p : Map E A) (q : Map F B) (r : Map G C)
    (smallE : Small.{u} E) (smallF : Small.{u} F) (smallG : Small.{u} G)

private def nameMap (raw : Map E F) : Map (displayed p smallE).total (displayed q smallF).total :=
  ((decode p smallE).value.thenMap raw).thenMap (encode q smallF).value

private def nameFamily {change : Map A B} (raw : FamilyMap p q change) :
    FamilyMap (displayed p smallE).projection (displayed q smallF).projection change :=
  (decode p smallE).thenFamily (raw.thenFamily (encode q smallF))

private theorem name_post {U : Context.{u}} (raw : Map E F) (tail : Map F U) (out : Map E U)
    (reads : raw.thenMap tail = out) : (nameMap p q smallE smallF raw).thenMap ((decode q smallF).value.thenMap tail) =
      (decode p smallE).value.thenMap out :=
  (congrArg (fun map => (((decode p smallE).value.thenMap raw).thenMap map).thenMap tail) (encode_decode q smallF)).trans
    (congrArg (decode p smallE).value.thenMap reads)

private theorem name_comp (first : Map E F) (next : Map F G) :
    (nameMap p q smallE smallF first).thenMap (nameMap q r smallF smallG next) =
      nameMap p r smallE smallG (first.thenMap next) :=
  congrArg (fun map => map.thenMap (encode r smallG).value)
    (name_post p q smallE smallF first next (first.thenMap next) rfl)

private theorem name_identity : nameMap p p smallE smallE (Map.identityMap E) = Map.identityMap _ := decode_encode p smallE

end Charts

variable {S R T A B D : Context.{u}} {first : Map S A} {next : Map R D} {target : Map T B}
  {oldBase : Map A B} {newBase : Map D B} {change : Map A D}
  (oldGraph : FamilyMap first target oldBase) (newGraph : FamilyMap next target newBase)
  (move : FamilyMap first next change)
  (baseSquare : change.thenMap newBase = oldBase)
  (triangle : move.value.thenMap newGraph.value = oldGraph.value)
  (firstKan : Kan Cofibrations.original first) (targetKan : Kan Cofibrations.original target)
  (nextKan : Kan Cofibrations.original next)
  (smallS : Small.{u} S) (smallT : Small.{u} T) (smallR : Small.{u} R)

private abbrev factorOver (f : FamilyMap first target oldBase) := (left f).value.thenMap first
private abbrev anchorOver (f : FamilyMap first target oldBase) := (anchorLeft f).value.thenMap first
private abbrev oldFactorSmall := smallTotal oldGraph smallS smallT
private abbrev newFactorSmall := smallTotal newGraph smallR smallT
private abbrev oldAnchorSmall := smallAnchor oldGraph smallS smallT
private abbrev newAnchorSmall := smallAnchor newGraph smallR smallT
private abbrev oldFactor := nativeModel oldGraph firstKan targetKan smallS smallT
private abbrev newFactor := nativeModel newGraph nextKan targetKan smallR smallT
private abbrev oldAnchor := nativeAnchor oldGraph firstKan smallS smallT
private abbrev newAnchor := nativeAnchor newGraph nextKan smallR smallT

private def rawFactor : FamilyMap (factorOver oldGraph) (factorOver newGraph) change where
  value := (totalMap oldGraph newGraph move baseSquare triangle).value
  over point := (congrArg (fun (map : Map (Total oldGraph) R) => next.apply (map.apply point)) (total_left oldGraph newGraph move baseSquare triangle)).trans
    (move.over ((left oldGraph).value.apply point))

private def rawAnchor : FamilyMap (anchorOver oldGraph) (anchorOver newGraph) change where
  value := anchorMap oldGraph newGraph move baseSquare triangle
  over point := (congrArg (fun (map : Map (Anchor oldGraph) R) => next.apply (map.apply point)) (anchor_left oldGraph newGraph move baseSquare triangle)).trans
    (move.over ((anchorLeft oldGraph).value.apply point))

/-- Map the exact small displayed graph carriers over the old
    refinement, with the target unchanged. -/
def displayedFactor : FamilyMap (oldFactor oldGraph firstKan targetKan smallS smallT).family.projection
    (newFactor newGraph targetKan nextKan smallT smallR).family.projection change :=
  nameFamily (factorOver oldGraph) (factorOver newGraph) (oldFactorSmall oldGraph smallS smallT)
    (newFactorSmall newGraph smallT smallR) (rawFactor oldGraph newGraph move baseSquare triangle)

/-- Map the actual reified based anchor charts. -/
def displayedAnchor : FamilyMap (oldAnchor oldGraph firstKan smallS smallT).family.projection
    (newAnchor newGraph nextKan smallT smallR).family.projection change :=
  nameFamily (anchorOver oldGraph) (anchorOver newGraph) (oldAnchorSmall oldGraph smallS smallT)
    (newAnchorSmall newGraph smallT smallR) (rawAnchor oldGraph newGraph move baseSquare triangle)

theorem displayedFactor_left :
    (displayedFactor oldGraph newGraph move baseSquare triangle firstKan targetKan nextKan smallS smallT smallR).value.thenMap
      (nativeLeft newGraph nextKan targetKan smallR smallT).value =
    (nativeLeft oldGraph firstKan targetKan smallS smallT).value.thenMap move.value :=
  name_post (factorOver oldGraph) (factorOver newGraph) (oldFactorSmall oldGraph smallS smallT)
    (newFactorSmall newGraph smallT smallR) _ _ _ (total_left oldGraph newGraph move baseSquare triangle)

theorem displayedFactor_right :
    (displayedFactor oldGraph newGraph move baseSquare triangle firstKan targetKan nextKan smallS smallT smallR).value.thenMap
      (nativeRight newGraph nextKan targetKan smallR smallT).value =
    (nativeRight oldGraph firstKan targetKan smallS smallT).value :=
  name_post (factorOver oldGraph) (factorOver newGraph) (oldFactorSmall oldGraph smallS smallT)
    (newFactorSmall newGraph smallT smallR) _ _ _ (total_right oldGraph newGraph move baseSquare triangle)

theorem displayedAnchor_left :
    (displayedAnchor oldGraph newGraph move baseSquare triangle firstKan nextKan smallS smallT smallR).value.thenMap
      (nativeAnchorLeft newGraph nextKan smallR smallT).value =
    (nativeAnchorLeft oldGraph firstKan smallS smallT).value.thenMap move.value :=
  name_post (anchorOver oldGraph) (anchorOver newGraph) (oldAnchorSmall oldGraph smallS smallT)
    (newAnchorSmall newGraph smallT smallR) _ _ _ (anchor_left oldGraph newGraph move baseSquare triangle)

theorem displayedAnchor_into :
    (displayedAnchor oldGraph newGraph move baseSquare triangle firstKan nextKan smallS smallT smallR).value.thenMap
      (nativeAnchorInto newGraph nextKan targetKan smallR smallT).value =
    (nativeAnchorInto oldGraph firstKan targetKan smallS smallT).value.thenMap
      (displayedFactor oldGraph newGraph move baseSquare triangle firstKan targetKan nextKan smallS smallT smallR).value := by
  let oldA := anchorOver oldGraph
  let newA := anchorOver newGraph
  let oldV := factorOver oldGraph
  let newV := factorOver newGraph
  let a := oldAnchorSmall oldGraph smallS smallT
  let b := newAnchorSmall newGraph smallT smallR
  let c := oldFactorSmall oldGraph smallS smallT
  let d := newFactorSmall newGraph smallT smallR
  exact (name_comp oldA newA newV a b d _ _).trans
    ((congrArg (nameMap oldA newV a d) (anchor_into oldGraph newGraph move baseSquare triangle)).trans
      (name_comp oldA oldV newV a c d _ _).symm)

theorem displayedAnchor_seed : (nativeAnchorSeed oldGraph firstKan smallS smallT).thenMap
    (displayedAnchor oldGraph newGraph move baseSquare triangle firstKan nextKan smallS smallT smallR).value =
      move.value.thenMap (nativeAnchorSeed newGraph nextKan smallR smallT) := by
  let oldA := anchorOver oldGraph
  let newA := anchorOver newGraph
  let a := oldAnchorSmall oldGraph smallS smallT
  let b := newAnchorSmall newGraph smallT smallR
  refine (congrArg (fun read => (((anchorSeed oldGraph).thenMap read).thenMap
    (anchorMap oldGraph newGraph move baseSquare triangle)).thenMap (encode newA b).value) (encode_decode oldA a)).trans ?_
  exact congrArg (fun read => read.thenMap (encode newA b).value) (anchor_seed oldGraph newGraph move baseSquare triangle)

/-- Reification keeps the identity arrow of the exact chosen graph. -/
theorem displayedFactor_id :
    (displayedFactor oldGraph oldGraph (FamilyMap.identityFamily first) rfl rfl
      firstKan targetKan firstKan smallS smallT smallS).value = Map.identityMap _ :=
  (congrArg (nameMap (factorOver oldGraph) (factorOver oldGraph)
    (oldFactorSmall oldGraph smallS smallT) (oldFactorSmall oldGraph smallS smallT)) (total_id oldGraph)).trans
      (name_identity (factorOver oldGraph) (oldFactorSmall oldGraph smallS smallT))

theorem displayedAnchor_id :
    (displayedAnchor oldGraph oldGraph (FamilyMap.identityFamily first) rfl rfl
      firstKan firstKan smallS smallT smallS).value = Map.identityMap _ :=
  (congrArg (nameMap (anchorOver oldGraph) (anchorOver oldGraph)
    (oldAnchorSmall oldGraph smallS smallT) (oldAnchorSmall oldGraph smallS smallT)) (anchor_id oldGraph)).trans
      (name_identity (anchorOver oldGraph) (oldAnchorSmall oldGraph smallS smallT))

section Retag

variable {newChange : Map A D} (other : FamilyMap first next newChange)
    (otherBase : newChange.thenMap newBase = oldBase) (otherTriangle : other.value.thenMap newGraph.value = oldGraph.value)

/-- An earlier strict composition can retag the base without changing
    either of the complete displayed comparison maps. -/
theorem displayedFactor_congr (sameBase : change = newChange) (sameValue : move.value = other.value) :
    (displayedFactor oldGraph newGraph move baseSquare triangle firstKan targetKan nextKan smallS smallT smallR).value =
    (displayedFactor oldGraph newGraph other otherBase otherTriangle firstKan targetKan nextKan smallS smallT smallR).value := by
  cases sameBase
  cases FamilyMap.equal_of_value_eq (fun point => congrArg (fun map => map.apply point) sameValue)
  rfl

theorem displayedAnchor_congr (sameBase : change = newChange) (sameValue : move.value = other.value) :
    (displayedAnchor oldGraph newGraph move baseSquare triangle firstKan nextKan smallS smallT smallR).value =
    (displayedAnchor oldGraph newGraph other otherBase otherTriangle firstKan nextKan smallS smallT smallR).value := by
  cases sameBase
  cases FamilyMap.equal_of_value_eq (fun point => congrArg (fun map => map.apply point) sameValue)
  rfl

end Retag

variable {U Q : Context.{u}} {last : Map U Q} {lastBase : Map Q B} {onward : Map D Q}
    (finalGraph : FamilyMap last target lastBase) (later : FamilyMap next last onward)
    (lastBaseSquare : onward.thenMap lastBase = newBase)
    (lastTriangle : later.value.thenMap finalGraph.value = newGraph.value)
    (lastKan : Kan Cofibrations.original last) (smallU : Small.{u} U)

/-- The small reified maps compose with the exact graph comparison
    instead of requiring a fresh choice at each composite. -/
theorem displayedFactor_comp :
    (displayedFactor oldGraph newGraph move baseSquare triangle firstKan targetKan nextKan smallS smallT smallR).value.thenMap
      (displayedFactor newGraph finalGraph later lastBaseSquare lastTriangle nextKan targetKan lastKan smallR smallT smallU).value =
    (displayedFactor oldGraph finalGraph (move.thenFamily later)
      (compositeBase baseSquare lastBaseSquare)
      (compositeTriangle (move := move) (triangle := triangle) (later := later) (lastTriangle := lastTriangle))
      firstKan targetKan lastKan smallS smallT smallU).value :=
  (name_comp (factorOver oldGraph) (factorOver newGraph) (factorOver finalGraph)
    (smallTotal oldGraph smallS smallT) (smallTotal newGraph smallR smallT) (smallTotal finalGraph smallU smallT) _ _).trans
    (congrArg (nameMap (factorOver oldGraph) (factorOver finalGraph)
      (smallTotal oldGraph smallS smallT) (smallTotal finalGraph smallU smallT))
      (total_comp oldGraph newGraph move baseSquare triangle finalGraph later lastBaseSquare lastTriangle))

theorem displayedAnchor_comp :
    (displayedAnchor oldGraph newGraph move baseSquare triangle firstKan nextKan smallS smallT smallR).value.thenMap
      (displayedAnchor newGraph finalGraph later lastBaseSquare lastTriangle nextKan lastKan smallR smallT smallU).value =
    (displayedAnchor oldGraph finalGraph (move.thenFamily later)
      (compositeBase baseSquare lastBaseSquare)
      (compositeTriangle (move := move) (triangle := triangle) (later := later) (lastTriangle := lastTriangle))
      firstKan lastKan smallS smallT smallU).value :=
  (name_comp (anchorOver oldGraph) (anchorOver newGraph) (anchorOver finalGraph)
    (smallAnchor oldGraph smallS smallT) (smallAnchor newGraph smallR smallT) (smallAnchor finalGraph smallU smallT) _ _).trans
    (congrArg (nameMap (anchorOver oldGraph) (anchorOver finalGraph)
      (smallAnchor oldGraph smallS smallT) (smallAnchor finalGraph smallU smallT))
      (anchor_comp oldGraph newGraph move baseSquare triangle finalGraph later lastBaseSquare lastTriangle))

end
end NatCubical.Glue.Sections.SignatureNativeKanGraphRefinement
