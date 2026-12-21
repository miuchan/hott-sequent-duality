import CubicalSignatureNativeTorusRelation
import CubicalKanBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare

open BoundSides (CubeSub)
open SquareAxes

universe u v w x

variable {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A} {d : Nat}
  {parameter : A.At d} {point : E.At d} {first middle last : E.At (d+1)}

private theorem edge_at {value : E.At ((d+1)+1)}
    (overSquare : over.apply value = A.restrict parameter (dropBoth d))
    (cut : CubeSub ((d+1)+1) (d+1)) (commutes : (dropBoth d).thenDo cut = CubeSub.weaken) :
    over.apply (E.restrict value cut) = A.restrict parameter CubeSub.weaken := by
  rw [← over.natural, overSquare, A.compose, commutes]

private theorem wall_at {value : E.At ((d+1)+1)}
    (overSquare : over.apply value = A.restrict parameter (dropBoth d))
    (cut : CubeSub ((d+1)+1) (d+1)) (commutes : (dropBoth d).thenDo cut = CubeSub.weaken) :
    over.apply (E.restrict (E.restrict value cut) CubeSub.weaken) =
      A.restrict (A.restrict parameter CubeSub.weaken) CubeSub.weaken.lift := by
  rw [← over.natural, edge_at overSquare cut commutes, A.compose, A.compose]
  rfl

variable (left : BasedSquare over parameter point first middle) (right : BasedSquare over parameter point middle last)

private def pasteWallK (k : Bool) : E.At ((d+1)+1) :=
  if k = true then right.value else E.restrict (E.restrict left.value (CubeSub.close k)) CubeSub.weaken

private def pasteWallJ (j : Bool) : E.At ((d+1)+1) :=
  E.restrict (E.restrict left.value (closeJ d j)) CubeSub.weaken

/-- The literal cap and four prescribed walls used by `BasedSquare.thenDo`. -/
def pasteBox : FourWallBox over d where
  line := A.restrict parameter CubeSub.weaken
  cap := left.value
  capAt := left.atBase.trans
    (congrArg (fun q => A.restrict q (dropBoth d)) (restrict_weaken_close A parameter false)).symm
  wallsK := pasteWallK left right
  wallsJ := pasteWallJ left
  wallKAt k := by
    cases k with
    | false => exact wall_at left.atBase (CubeSub.close false) rfl
    | true => exact right.atBase.trans (A.compose parameter CubeSub.weaken CubeSub.weaken.lift).symm
  wallJAt j := wall_at left.atBase (closeJ d j) rfl
  wallKLower k := by
    cases k with
    | false => exact restrict_weaken_close E _ false
    | true => exact right.lower.trans left.upper.symm
  wallJLower _ := restrict_weaken_close E _ false
  corners k j := by
    change E.restrict (pasteWallK left right k) (CubeSub.close j).lift =
      E.restrict (pasteWallJ left j) (CubeSub.close k).lift
    unfold pasteWallJ
    rw [restrict_weaken_lift]
    cases k with
    | false =>
      change E.restrict (E.restrict (E.restrict left.value (CubeSub.close false)) CubeSub.weaken)
        (CubeSub.close j).lift = _
      rw [restrict_weaken_lift]
      exact congrArg (fun corner => E.restrict corner CubeSub.weaken) (Box.end_restrict left.value (CubeSub.close j) false)
    | true =>
      exact (right.side j).trans (congrArg (fun corner => E.restrict corner CubeSub.weaken)
        ((congrArg (fun edge => E.restrict edge (CubeSub.close true)) (left.side j)).trans
          (restrict_weaken_close E point true))).symm

theorem pasteBox_composite (kan : Kan Cofibrations.original over) :
    (pasteBox left right).composite kan = (BasedSquare.thenDo kan left right).value := rfl

variable {F : Presheaf.{w}} {B : Presheaf.{x}} {target : Map F B} {base : Map A B}
  (maps : FamilyMap over target base)

/-- Postcompose the whole square, including both fixed edges. -/
def postcompose (square : BasedSquare over parameter point first last) :
    BasedSquare target (base.apply parameter) (maps.value.apply point) (maps.value.apply first) (maps.value.apply last) where
  value := maps.value.apply square.value
  atBase := (maps.over square.value).trans
    ((congrArg base.apply square.atBase).trans (base.natural parameter (dropBoth d)).symm)
  lower := (maps.value.natural square.value (CubeSub.close false)).trans (congrArg maps.value.apply square.lower)
  upper := (maps.value.natural square.value (CubeSub.close true)).trans (congrArg maps.value.apply square.upper)
  side j := (maps.value.natural square.value (closeJ d j)).trans
    ((congrArg maps.value.apply (square.side j)).trans (maps.value.natural point CubeSub.weaken).symm)

theorem postcompose_reverse (square : BasedSquare over parameter point first last) :
    postcompose maps square.reverse = (postcompose maps square).reverse :=
  BasedSquare.ext (maps.value.natural square.value (reverseLineSub (d+1))).symm

private theorem mapped_k (side : Bool) : maps.value.apply ((pasteBox left right).wallsK side) =
    (pasteBox (postcompose maps left) (postcompose maps right)).wallsK side := by
  cases side with
  | false =>
    exact (maps.value.natural (E.restrict left.value (CubeSub.close false)) CubeSub.weaken).symm.trans
      (congrArg (fun endValue => F.restrict endValue CubeSub.weaken) (maps.value.natural left.value (CubeSub.close false)).symm)
  | true => rfl

private theorem mapped_j (side : Bool) : maps.value.apply ((pasteBox left right).wallsJ side) =
    (pasteBox (postcompose maps left) (postcompose maps right)).wallsJ side :=
  (maps.value.natural (E.restrict left.value (closeJ d side)) CubeSub.weaken).symm.trans
    (congrArg (fun endValue => F.restrict endValue CubeSub.weaken) (maps.value.natural left.value (closeJ d side)).symm)

private abbrev input := pasteBox left right
private abbrev output := pasteBox (postcompose maps left) (postcompose maps right)

/-- The family map carries the entire chosen source instruction to
    the target pasting box. No equation for the chosen fillers is required. -/
theorem map_pasteBox : maps.mapBox (input left right).box = (output left right maps).box := by
  apply Box.ext_components
  · exact (base.natural (A.restrict parameter CubeSub.weaken) (dropBoth d).lift).symm.trans
      (congrArg (fun q => B.restrict q (dropBoth d).lift) (base.natural parameter CubeSub.weaken).symm)
  · rfl
  · rfl
  · intro e sub sourceFace targetFace
    let source := input left right
    let target := output left right maps
    have k (side : Bool) (active : (onK d side).holds sub) :
        maps.value.apply (source.side.value sub sourceFace) = target.side.value sub targetFace :=
      (congrArg maps.value.apply (source.side_k side sub active sourceFace)).trans
        ((maps.value.natural _ _).symm.trans
          ((congrArg (fun wall => F.restrict wall ((dropK d).thenDo sub).lift) (mapped_k left right maps side)).trans
            (target.side_k side sub active targetFace).symm))
    have j (side : Bool) (active : (onJ d side).holds sub) :
        maps.value.apply (source.side.value sub sourceFace) = target.side.value sub targetFace :=
      (congrArg maps.value.apply (source.side_j side sub active sourceFace)).trans
        ((maps.value.natural _ _).symm.trans
          ((congrArg (fun wall => F.restrict wall ((dropJ d).thenDo sub).lift) (mapped_j left right maps side)).trans
            (target.side_j side sub active targetFace).symm))
    rcases sourceFace with (kZero | kOne) | (jZero | jOne)
    · exact k false kZero
    · exact k true kOne
    · exact j false jZero
    · exact j true jOne

private def filler {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A}
    (kan : Kan Cofibrations.original over) (box : Box over d) (allowed : Cofibrations.original.allows box.extent) : FillingImage box :=
  ⟨kan.cchmFilling.fill box allowed, kan.cchmFilling.atParameter box allowed,
    kan.cchmFilling.lower box allowed, kan.cchmFilling.onSide box allowed⟩

private def relabel {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A} {before after : Box over d}
    (same : before = after) (image : FillingImage before) : FillingImage after := same ▸ image

private theorem relabel_value {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A} {before after : Box over d}
    (same : before = after) (image : FillingImage before) : (relabel same image).value = image.value := by
  cases same
  rfl

variable (sourceKan : Kan Cofibrations.original over) (targetKan : Kan Cofibrations.original target)

/-- Map the entire source filler, with its cap and every prescribed
    target wall recorded by the type `FillingImage`. -/
def mappedFiller : FillingImage (output left right maps).box :=
  relabel (map_pasteBox left right maps)
    (maps.mapImage (filler sourceKan (input left right).box (input left right).allowed))

theorem mappedFiller_value : (mappedFiller left right maps sourceKan).value =
    maps.value.apply (sourceKan.cchmFilling.fill (input left right).box (input left right).allowed) :=
  relabel_value _ _

private abbrev image := mappedFiller left right maps sourceKan
private abbrev comparedBox := (image left right maps sourceKan).enlarged
private theorem allowNewestTrue (degree : Nat) : Cofibrations.original.allows (Extent.newest degree true) :=
  Extent.newest_allowed degree true

private abbrev comparedAllowed := Cofibrations.original.union (Extent.newest_allowed ((d+1)+1) true)
  (Cofibrations.original.pull (output left right maps).allowed CubeSub.weaken)

/-- A comparison of the entire two fillings, before taking their top faces. -/
def postcomposePastingFill : F.At ((((d+1)+1)+1)+1) :=
  targetKan.cchmFilling.fill (comparedBox left right maps sourceKan) (comparedAllowed left right maps)

theorem postcomposePastingFill_at : target.apply (postcomposePastingFill left right maps sourceKan targetKan) =
    B.restrict (output left right maps).box.parameter CubeSub.weaken.lift :=
  targetKan.cchmFilling.atParameter _ _

theorem postcomposePastingFill_cap :
    F.restrict (postcomposePastingFill left right maps sourceKan targetKan) (CubeSub.close false) =
      F.restrict (output left right maps).cap CubeSub.weaken :=
  targetKan.cchmFilling.lower _ _

theorem postcomposePastingFill_walls {e : Nat} (sub : CubeSub ((d+1)+1) e)
    (active : (output left right maps).box.extent.holds sub) :
    F.restrict (postcomposePastingFill left right maps sourceKan targetKan) sub.lift.lift =
      F.restrict ((output left right maps).side.value sub active) CubeSub.weaken.lift := by
  let box := (output left right maps).box
  have visible : box.extent.holds (exteriorMap sub.lift) := by
    change box.extent.holds (CubeSub.weaken.thenDo sub.lift)
    rw [weaken_lift]
    exact box.extent.stable active CubeSub.weaken
  exact (targetKan.cchmFilling.onSide (comparedBox left right maps sourceKan) _ sub.lift (.inr visible)).trans
    (((image left right maps sourceKan).enlarged_on_exterior sub.lift visible).trans
      ((box.side.value_congr (weaken_lift sub) visible _).trans
        (box.side.natural sub CubeSub.weaken active (box.extent.stable active CubeSub.weaken)).symm))

private theorem kActive (side : Bool) : (output left right maps).box.extent.holds (CubeSub.close side) := by
  have active : (onK d side).holds (CubeSub.close side) := Extent.newest_close_active (d+1) side
  cases side
  · exact .inl (.inl active)
  · exact .inl (.inr active)

private theorem jActive (side : Bool) : (output left right maps).box.extent.holds (closeJ d side) := by
  have active := onJ_close d side
  cases side
  · exact .inr (.inl active)
  · exact .inr (.inr active)

theorem postcomposePastingFill_k (side : Bool) :
    F.restrict (postcomposePastingFill left right maps sourceKan targetKan) (CubeSub.close side).lift.lift =
      F.restrict ((output left right maps).wallsK side) CubeSub.weaken.lift := by
  rw [postcomposePastingFill_walls left right maps sourceKan targetKan _ (kActive left right maps side)]
  rw [(output left right maps).side_k side _ (Extent.newest_close_active (d+1) side) (kActive left right maps side)]
  change F.restrict (F.restrict ((output left right maps).wallsK side)
    (CubeSub.identity : CubeSub (d+1) (d+1)).lift) CubeSub.weaken.lift = _
  rw [cube_lift_identity, F.identity]

theorem postcomposePastingFill_j (side : Bool) :
    F.restrict (postcomposePastingFill left right maps sourceKan targetKan) (closeJ d side).lift.lift =
      F.restrict ((output left right maps).wallsJ side) CubeSub.weaken.lift := by
  rw [postcomposePastingFill_walls left right maps sourceKan targetKan _ (jActive left right maps side)]
  rw [(output left right maps).side_j side _ (onJ_close d side) (jActive left right maps side)]
  rw [dropJ_close, cube_lift_identity, F.identity]

/-- The upper comparison between target-selected pasting and the
    postcomposed source-selected pasting. -/
def postcomposePasting : F.At (((d+1)+1)+1) :=
  (image left right maps sourceKan).preservation targetKan allowNewestTrue (output left right maps).allowed

theorem postcomposePasting_upper_face :
    F.restrict (postcomposePastingFill left right maps sourceKan targetKan) (CubeSub.close true) =
      postcomposePasting left right maps sourceKan targetKan :=
  targetKan.cchmFilling.upper _ _

theorem postcomposePasting_at : target.apply (postcomposePasting left right maps sourceKan targetKan) =
    B.restrict (B.restrict (base.apply parameter) (dropBoth d)) CubeSub.weaken := by
  refine ((image left right maps sourceKan).preservation_at targetKan allowNewestTrue _).trans ?_
  exact congrArg (fun q => B.restrict q CubeSub.weaken)
    ((Box.end_restrict (output left right maps).line (dropBoth d) true).symm.trans
      (congrArg (fun q => B.restrict q (dropBoth d)) (restrict_weaken_close B (base.apply parameter) true)))

theorem postcomposePasting_zero : F.restrict (postcomposePasting left right maps sourceKan targetKan) (CubeSub.close false) =
    (BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right)).value :=
  (image left right maps sourceKan).preservation_lower targetKan allowNewestTrue _

theorem postcomposePasting_one : F.restrict (postcomposePasting left right maps sourceKan targetKan) (CubeSub.close true) =
    maps.value.apply (BasedSquare.thenDo sourceKan left right).value := by
  refine ((image left right maps sourceKan).preservation_upper targetKan allowNewestTrue _).trans ?_
  rw [mappedFiller_value left right maps sourceKan, maps.value.natural]
  exact congrArg maps.value.apply (sourceKan.cchmFilling.upper (input left right).box (input left right).allowed)

theorem postcomposePasting_fixed {e : Nat} (sub : CubeSub ((d+1)+1) e)
    (active : (output left right maps).box.extent.holds sub) :
    F.restrict (postcomposePasting left right maps sourceKan targetKan) sub.lift =
      F.restrict (F.restrict (BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right)).value sub) CubeSub.weaken :=
  ((image left right maps sourceKan).preservation_on_exterior targetKan allowNewestTrue _ sub active).trans
    (congrArg (fun wall => F.restrict wall CubeSub.weaken)
      (targetKan.onSide (output left right maps).box (output left right maps).allowed sub active)).symm

theorem postcomposePasting_fixed_k (side : Bool) :
    F.restrict (postcomposePasting left right maps sourceKan targetKan) (CubeSub.close side).lift =
      F.restrict (maps.value.apply (if side then last else first)) CubeSub.weaken := by
  have wall := postcomposePasting_fixed left right maps sourceKan targetKan _ (kActive left right maps side)
  cases side
  · exact wall.trans (congrArg (fun value => F.restrict value CubeSub.weaken)
      ((BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right)).lower))
  · exact wall.trans (congrArg (fun value => F.restrict value CubeSub.weaken)
      ((BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right)).upper))

theorem postcomposePasting_fixed_j (side : Bool) :
    F.restrict (postcomposePasting left right maps sourceKan targetKan) (closeJ d side).lift =
      F.restrict (F.restrict (maps.value.apply point) CubeSub.weaken) CubeSub.weaken :=
  (postcomposePasting_fixed left right maps sourceKan targetKan _ (jActive left right maps side)).trans
    (congrArg (fun value => F.restrict value CubeSub.weaken)
      ((BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right)).side side))

section Pull

variable {e : Nat} (sub : CubeSub d e)
  {laterParameter : A.At e} {laterPoint : E.At e} {first' middle' last' : E.At (e+1)}
  (parameterEq : A.restrict parameter sub = laterParameter)
  (left' : BasedSquare over laterParameter laterPoint first' middle')
  (right' : BasedSquare over laterParameter laterPoint middle' last')
  (leftEq : E.restrict left.value sub.lift.lift = left'.value)
  (rightEq : E.restrict right.value sub.lift.lift = right'.value)

include parameterEq leftEq rightEq

theorem pasteBox_pull : (pasteBox left right).pull sub = pasteBox left' right' := by
  apply FourWallBox.eq_fields
  · exact (restrict_weaken_lift A parameter sub).trans (congrArg (fun base => A.restrict base CubeSub.weaken) parameterEq)
  · exact leftEq
  · intro side
    cases side with
    | false =>
      exact (restrict_weaken_lift E (E.restrict left.value (CubeSub.close false)) sub.lift).trans
        (congrArg (fun path => E.restrict path CubeSub.weaken)
          ((Box.end_restrict left.value sub.lift false).trans (congrArg (fun square => E.restrict square (CubeSub.close false)) leftEq)))
    | true => exact rightEq
  · intro side
    have moved : E.restrict (E.restrict left.value (closeJ d side)) sub.lift =
        E.restrict (E.restrict left.value sub.lift.lift) (closeJ e side) := by
      rw [E.compose, E.compose, closeJ_lift]
    exact (restrict_weaken_lift E (E.restrict left.value (closeJ d side)) sub.lift).trans
      (congrArg (fun path => E.restrict path CubeSub.weaken)
        (moved.trans (congrArg (fun square => E.restrict square (closeJ e side)) leftEq)))

private theorem input_pull : (input left right).box.pull sub.lift.lift = (input left' right').box :=
  ((input left right).box_pull sub).trans (congrArg FourWallBox.box (pasteBox_pull left right sub parameterEq left' right' leftEq rightEq))

private theorem output_pull : (output left right maps).box.pull sub.lift.lift = (output left' right' maps).box :=
  ((output left right maps).box_pull sub).trans (congrArg FourWallBox.box
    (pasteBox_pull (postcompose maps left) (postcompose maps right) sub
      ((base.natural parameter sub).trans (congrArg base.apply parameterEq)) (postcompose maps left') (postcompose maps right')
      ((maps.value.natural left.value sub.lift.lift).trans (congrArg maps.value.apply leftEq))
      ((maps.value.natural right.value sub.lift.lift).trans (congrArg maps.value.apply rightEq))))

private theorem image_pull :
    ((image left right maps sourceKan).pull sub.lift.lift).value = (image left' right' maps sourceKan).value := by
  change F.restrict (mappedFiller left right maps sourceKan).value sub.lift.lift.lift = (mappedFiller left' right' maps sourceKan).value
  rw [mappedFiller_value, mappedFiller_value, maps.value.natural]
  exact congrArg maps.value.apply
    ((sourceKan.cchmFilling.natural (input left right).box (input left right).allowed sub.lift.lift).trans
      (sourceKan.cchmFilling.fill_equal (input_pull left right sub parameterEq left' right' leftEq rightEq) _ _))

/-- The protected comparison commutes with every exterior substitution,
    allowing the restricted squares to be supplied by their exact values. -/
theorem postcomposePasting_natural :
    F.restrict (postcomposePasting left right maps sourceKan targetKan) sub.lift.lift.lift =
      postcomposePasting left' right' maps sourceKan targetKan :=
  ((image left right maps sourceKan).preservation_pull targetKan allowNewestTrue (output left right maps).allowed sub.lift.lift).trans
    (FillingImage.preservation_equal _ targetKan allowNewestTrue _ (output_pull left right maps sub parameterEq left' right' leftEq rightEq)
      (image_pull left right maps sourceKan sub parameterEq left' right' leftEq rightEq) (output left' right' maps).allowed)

end Pull

end NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare
